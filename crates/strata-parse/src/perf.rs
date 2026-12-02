#[path = "../tests/support/note.rs"]
mod note;

use crate::{Edit, build, parse, reparse, seq};

struct Cost {
    lines: usize,
    nodes: usize,
    region: usize,
}

fn insert_cost(doc: &crate::Document, text: &str, at: usize, insert: &str, check: bool) -> Cost {
    let new = format!("{}{insert}{}", &text[..at], &text[at..]);
    let edit = Edit {
        start: at,
        old_end: at,
        new_end: at + insert.len(),
    };
    let (lines, nodes) = (build::lines_stepped(), seq::nodes_built());
    let re = reparse(doc, &new, edit).expect("the edit matches both texts");
    let cost = Cost {
        lines: build::lines_stepped() - lines,
        nodes: seq::nodes_built() - nodes,
        region: re.region.end - re.region.start,
    };
    if check {
        assert_eq!(re.document, parse(&new), "insert {insert:?} at {at}");
    }
    cost
}

fn line_starts(text: &str) -> Vec<usize> {
    std::iter::once(0)
        .chain(text.match_indices('\n').map(|(i, _)| i + 1))
        .filter(|&i| i < text.len())
        .collect()
}

pub(crate) fn typing_positions(text: &str, starts: &[usize]) -> Vec<usize> {
    let b = text.as_bytes();
    starts
        .iter()
        .filter_map(|&line| {
            let end = line
                + b[line..]
                    .iter()
                    .position(|&c| c == b'\n')
                    .unwrap_or(b.len() - line);
            let last = *b.get(end.checked_sub(1)?)?;
            (end > line && (last.is_ascii_alphanumeric() || last == b'.' || last == b')'))
                .then_some(end)
        })
        .collect()
}

#[test]
fn typing_a_letter_anywhere_in_a_1mb_note_steps_few_lines_and_builds_few_nodes() {
    let text = note::realistic_note(1 << 20);
    let doc = parse(&text);
    let log = doc.block_count().ilog2() as usize + 1;
    let starts = line_starts(&text);
    let mut worst = (0, 0, 0);
    let ends = typing_positions(&text, &starts);
    assert!(ends.len() > 10_000);
    for (k, &at) in ends.iter().enumerate().step_by(3) {
        let cost = insert_cost(&doc, &text, at, "x", k % 900 == 0);
        worst = (
            worst.0.max(cost.lines),
            worst.1.max(cost.nodes),
            worst.2.max(cost.region),
        );
        assert!(
            cost.lines <= 24,
            "{} lines stepped for an x at {at}",
            cost.lines
        );
        assert!(
            cost.nodes <= 12 * log,
            "{} tree nodes built for an x at {at}, bound {}",
            cost.nodes,
            12 * log
        );
    }
    println!(
        "1 MB note, {} blocks: worst {} lines stepped, {} nodes built, {} bytes rebuilt",
        doc.block_count(),
        worst.0,
        worst.1,
        worst.2
    );
}

#[test]
fn full_parse_steps_each_line_once() {
    for bytes in [1 << 14, 1 << 17, 1 << 20] {
        let text = note::realistic_note(bytes);
        let before = build::lines_stepped();
        let doc = parse(&text);
        let body = text.find("\n---\n").map_or(0, |i| i + 5);
        assert_eq!(
            build::lines_stepped() - before,
            line_starts(&text[body..]).len()
        );
        assert!(doc.block_count() > bytes / 200);
    }
}

#[test]
fn opening_display_math_at_the_top_re_steps_to_the_end_once() {
    let text = note::realistic_note(1 << 18);
    let doc = parse(&text);
    let body = text.find("\n---\n").map_or(0, |i| i + 5);
    let cost = insert_cost(&doc, &text, body, "$$\n", true);
    let remaining = line_starts(&text[body..]).len();
    assert!(cost.lines <= remaining + 1, "{} > {remaining}", cost.lines);
    assert!(cost.lines >= remaining, "{} < {remaining}", cost.lines);
}
