#[path = "support/note.rs"]
mod note;

use std::time::{Duration, Instant};

use strata_parse::{Document, Edit, parse, reparse};

fn best_of<T>(runs: usize, mut run: impl FnMut() -> T) -> (T, Duration) {
    let mut best = Duration::MAX;
    let mut out = None;
    for _ in 0..runs {
        let started = Instant::now();
        let value = run();
        best = best.min(started.elapsed());
        out = Some(value);
    }
    (out.expect("the loop runs at least once"), best)
}

fn insert(doc: &Document, text: &str, at: usize, piece: &str) -> (String, Duration, usize) {
    let new = format!("{}{piece}{}", &text[..at], &text[at..]);
    let edit = Edit {
        start: at,
        old_end: at,
        new_end: at + piece.len(),
    };
    let (re, took) = best_of(3, || reparse(doc, &new, edit).expect("the edit matches"));
    let rebuilt = re.region.end - re.region.start;
    (new, took, rebuilt)
}

fn text_line_ends(text: &str) -> Vec<usize> {
    let b = text.as_bytes();
    text.match_indices('\n')
        .map(|(i, _)| i)
        .filter(|&i| i > 0 && (b[i - 1].is_ascii_alphanumeric() || matches!(b[i - 1], b'.' | b')')))
        .collect()
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "timing bounds hold for release builds only"
)]
fn full_parse_time_grows_linearly() {
    let mut times = Vec::new();
    for bytes in [1 << 17, 1 << 18, 1 << 19, 1 << 20] {
        let text = note::realistic_note(bytes);
        let (_, took) = best_of(5, || parse(&text));
        println!("full parse of {} bytes: {took:?}", text.len());
        times.push((text.len(), took));
    }
    let (small_len, small) = times[0];
    let (large_len, large) = times[3];
    let ratio = large.as_secs_f64() / small.as_secs_f64();
    let size_ratio = large_len as f64 / small_len as f64;
    assert!(
        ratio < size_ratio * 2.0,
        "parse time grew {ratio:.1}x for {size_ratio:.1}x more text"
    );
    assert!(
        large < Duration::from_millis(100),
        "1 MB parse took {large:?}"
    );
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "timing bounds hold for release builds only"
)]
fn typing_in_a_1mb_note_reparses_in_under_5ms() {
    let text = note::realistic_note(1 << 20);
    let doc = parse(&text);
    let ends = text_line_ends(&text);
    let mut times: Vec<Duration> = Vec::new();
    for &at in ends.iter().step_by(ends.len() / 400) {
        let (new, took, _) = insert(&doc, &text, at, "x");
        if times.len().is_multiple_of(100) {
            let edit = Edit {
                start: at,
                old_end: at,
                new_end: at + 1,
            };
            assert_eq!(
                reparse(&doc, &new, edit).expect("matches").document,
                parse(&new)
            );
        }
        times.push(took);
    }
    times.sort();
    let median = times[times.len() / 2];
    let p99 = times[times.len() * 99 / 100];
    let max = times[times.len() - 1];
    println!(
        "one-letter edits on a {} byte note ({} blocks), {} samples: median {median:?}, p99 {p99:?}, max {max:?}",
        text.len(),
        doc.block_count(),
        times.len()
    );
    assert!(
        max < Duration::from_millis(5),
        "slowest one-letter edit took {max:?}"
    );
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "timing bounds hold for release builds only"
)]
fn worst_cases_are_measured() {
    let text = note::realistic_note(1 << 20);
    let doc = parse(&text);
    let body = text.find("\n---\n").map_or(0, |i| i + 5);
    let (new, took, rebuilt) = insert(&doc, &text, body, "$$\n");
    println!("$$ at the top of a 1 MB note: {took:?}, rebuilt {rebuilt} bytes");
    let edit = Edit {
        start: body,
        old_end: body,
        new_end: body + 3,
    };
    assert_eq!(
        reparse(&doc, &new, edit).expect("matches").document,
        parse(&new)
    );
    assert!(took < Duration::from_millis(200), "took {took:?}");

    let list: String = (0..65_536).map(|i| format!("- item {i} #t\n")).collect();
    let list_doc = parse(&list);
    let at = list.len() / 2;
    let at = at + list[at..].find('\n').unwrap_or(0);
    let (_, took, rebuilt) = insert(&list_doc, &list, at, "x");
    println!(
        "one letter inside a 65536-item list ({} bytes): {took:?}, rebuilt {rebuilt} bytes",
        list.len()
    );
    assert!(took < Duration::from_millis(500), "took {took:?}");

    let mut quote = String::new();
    let mut i = 0;
    while quote.len() < 1 << 20 {
        quote.push_str(&format!("> line {i} with $x$ and #tag\n"));
        if i % 5 == 4 {
            quote.push_str(">\n");
        }
        i += 1;
    }
    let quote_doc = parse(&quote);
    let at = quote.len() / 2;
    let at = at + quote[at..].find('\n').unwrap_or(0);
    let (_, took, rebuilt) = insert(&quote_doc, &quote, at, "x");
    println!(
        "one letter inside a {} byte block quote: {took:?}, rebuilt {rebuilt} bytes",
        quote.len()
    );
    assert!(took < Duration::from_millis(500), "took {took:?}");
}

const DENSE: &[&str] = &[
    "- $$\n  x = 1\n  $$\n",
    "> $$\n> x = 1\n> $$\n>\n",
    "> $$\n",
    "$$\nx = 1\n$$\n",
    "- $$\n",
    "- $$\n\n",
    "1. $$\n   x\n",
    "- - $$\n",
    "- > $$\n",
    "> - $$\n",
    "> $$\nx\n",
    "> $$\n- x\n",
    "$$\n===\n",
    "$$\n",
    "[a](b) [",
    "[a](b) [\n",
    "[a]: /u\n",
];

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "timing bounds hold for release builds only"
)]
fn dense_shapes_parse_and_reparse_within_bounds() {
    for unit in DENSE {
        let text = unit.repeat((1 << 19) / unit.len());
        let (doc, parse_time) = best_of(3, || parse(&text));
        let middle = text.len() / 2;
        let at = (middle..text.len())
            .find(|&i| text.as_bytes()[i] == b'\n')
            .unwrap_or(middle);
        let (new, took, rebuilt) = insert(&doc, &text, at, " ");
        let edit = Edit {
            start: at,
            old_end: at,
            new_end: at + 1,
        };
        assert_eq!(
            reparse(&doc, &new, edit).expect("matches").document,
            parse(&new),
            "{unit:?}"
        );
        println!(
            "{unit:?} ({} bytes): parse {parse_time:?}, one-space reparse {took:?}, rebuilt {rebuilt} bytes",
            text.len()
        );
        assert!(
            parse_time < Duration::from_millis(150),
            "{unit:?}: parse {parse_time:?}"
        );
        assert!(
            took < Duration::from_millis(150),
            "{unit:?}: reparse {took:?}"
        );
    }
}
