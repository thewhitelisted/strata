use std::fmt::Write as _;
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};

use crate::block::tests::{
    DEFINITION_REGRESSIONS, DENSE_MATH, REGRESSIONS, capped_staircase, definition_shape,
    hunt_document, item_staircase, overshoot_document, quote_staircase,
};
use crate::block::{BlockParser, restart_case, restart_case_with};
use crate::{Block, BlockKind, Edit, parse, reparse, restart_point};

const FRAGMENTS: &[&str] = &[
    "[x]: /u\n",
    "[y]: /v\n",
    "\"t\"\n",
    "a\n",
    "b c\n",
    "# h\n",
    "h\n",
    "\n",
    "\n",
    "\n",
    "$$\n",
    "$$ x $$\n",
    "> $$\n",
    "> a\n",
    ">\n",
    "- $$\n",
    "  $$\n",
    "- a\n",
    "- [ ] t\n",
    "1. a\n",
    "---\n",
    "===\n",
    "```\n",
    "<div>\n",
    "    code\n",
    "$x$ ",
    "\r\n",
    "é",
    "#t ",
    "[b]:\n",
    "[b]:\n/u\n",
    "[b]: /u\n\"t\"\n",
    "[b]:\n/u\n'multi\nline'\n",
    "1.\n",
    "    $$\n",
    "lazy\n",
    "<pre>\n",
    "</pre>\n",
    "<!--\n",
    "-->\n",
    "<?\n",
    "?>\n",
    "<![CDATA[\n",
    "]]>\n",
    "<!X\n",
    "</div>\n",
    "<x-y>\n",
    "````\n",
    "~~~\n",
];

const INSERTS: &[&str] = &[
    "",
    "a",
    "\n",
    "$$",
    "[x]: /u\n",
    "# ",
    "> ",
    "- ",
    "```\n",
    "---\n",
];

const FRONTMATTER: &str = "---\ntags: [a]\n---\n";

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn boundaries(text: &str) -> Vec<usize> {
    text.char_indices()
        .map(|(i, _)| i)
        .chain([text.len()])
        .collect()
}

fn blocks_line(blocks: &[Block]) -> String {
    let mut out = format!("{}", blocks.len());
    for b in blocks {
        let defs = u8::from(matches!(b.kind, BlockKind::LinkDefinitions));
        write!(out, " {} {} {defs}", b.span.start, b.span.end).expect("writing to a String");
    }
    out
}

fn blocks_answer(blocks: &[Block]) -> String {
    blocks
        .iter()
        .map(|b| {
            let defs = u8::from(matches!(b.kind, BlockKind::LinkDefinitions));
            format!("{} {} {defs}", b.span.start, b.span.end)
        })
        .collect::<Vec<_>>()
        .join(" ")
}

fn body(blocks: &[Block]) -> (usize, &[Block]) {
    match blocks.split_first() {
        Some((first, rest)) if matches!(first.kind, BlockKind::Frontmatter(_)) => {
            (first.span.end, rest)
        }
        _ => (0, blocks),
    }
}

struct Case {
    question: String,
    expected: String,
    label: String,
}

fn splice_case(rng: &mut Rng) -> Option<Case> {
    let mut old = String::new();
    if rng.below(4) == 0 {
        old.push_str(FRONTMATTER);
    }
    for _ in 0..rng.below(30) {
        old.push_str(FRAGMENTS[rng.below(FRAGMENTS.len())]);
    }
    let bounds = boundaries(&old);
    let fixed = if old.starts_with(FRONTMATTER) {
        FRONTMATTER.len()
    } else {
        0
    };
    let bounds: Vec<usize> = bounds.into_iter().filter(|&b| b >= fixed).collect();
    let a = bounds[rng.below(bounds.len())];
    let b = bounds[rng.below(bounds.len())];
    let (start, old_end) = (a.min(b), a.max(b).min(a.min(b) + 6));
    let old_end = (old_end..=old.len())
        .find(|&i| old.is_char_boundary(i))
        .unwrap_or(old.len());
    let insert = INSERTS[rng.below(INSERTS.len())];
    let new = format!("{}{}{}", &old[..start], insert, &old[old_end..]);
    let previous = parse(&old);
    let full = parse(&new);
    let previous_blocks = previous.blocks();
    if body(&previous_blocks).0 != body(&full.blocks()).0 {
        return None;
    }
    let edit = Edit {
        start,
        old_end,
        new_end: start + insert.len(),
    };
    let (body_start, old_body) = body(&previous_blocks);
    let skipped = previous_blocks.len() - old_body.len();
    let (restart, keep) = restart_point(&previous.blocks, skipped, body_start, edit.start);
    let keep = keep - skipped;
    let fresh: Vec<Block> = BlockParser::new(&new, restart).collect();
    let rust = reparse(&previous, &new, edit).expect("the edit matches both texts");
    assert_eq!(rust.document, full, "{old:?} -> {new:?}");
    let rust_blocks = rust.document.blocks();
    let (_, rust_body) = body(&rust_blocks);
    Some(Case {
        question: format!(
            "S {body_start} {} {} {} {} {}",
            edit.start,
            edit.old_end,
            edit.new_end,
            blocks_line(old_body),
            blocks_line(&fresh)
        ),
        expected: format!(
            "restart {restart} keep {keep} blocks {}",
            blocks_answer(rust_body)
        ),
        label: format!("{old:?} -> {new:?}"),
    })
}

fn document_case(rng: &mut Rng) -> Case {
    let mut text = String::new();
    for _ in 0..rng.below(30) {
        text.push_str(FRAGMENTS[rng.below(FRAGMENTS.len())]);
    }
    let doc = parse(&text);
    let mut question = format!("D {}", doc.len);
    for b in &doc.blocks() {
        write!(question, " {} {}", b.span.start, b.span.end).expect("writing to a String");
    }
    let gaps: Vec<String> = doc
        .gaps()
        .iter()
        .map(|g| format!("{} {}", g.start, g.end))
        .collect();
    Case {
        question,
        expected: format!("gaps {}", gaps.join(" ")),
        label: format!("{text:?}"),
    }
}

const RESTART_FRAGMENTS: &[&str] = &[
    "$$",
    "$$",
    "$",
    "\\",
    "`",
    "```",
    "---",
    "- ",
    "1. ",
    "> ",
    ">",
    "<?",
    "?>",
    "[a]: /u",
    "#",
    "a",
    "b c",
    "    ",
    "\t",
    " ",
    "\n",
    "\n",
    "\n",
    "\n\n",
    "\r\n",
    "é",
    "> $$",
    "- $$",
    "  $$",
    "$$ x $$",
    "$$\n",
    "===",
    "- - $$",
    "> - $$",
    "- > $$",
    "1. $$",
    "<div>",
    "[b]:\n",
    "[b]:\n/u\n",
    "[b]: /u\n\"t\"\n",
    "[b]:\n/u\n'multi\nline'\n",
    "1.\n",
    "-\n",
    "    >\n",
    "    $$\n",
    "===\n",
    "---\n",
    "> a\nlazy\n",
    "<pre>",
    "</pre>",
    "<!--",
    "-->",
    "<![CDATA[",
    "]]>",
    "<!X",
    "</div>",
    "<x-y>",
    "<script>",
    "</script>",
    "````",
    "~~~~",
    "~~~",
];

fn hunted_shapes() -> Vec<String> {
    let mut out = Vec::new();
    for (pre, head) in [
        ("", "a\n"),
        ("> ", "> a\n"),
        ("  ", "- a\n"),
        ("- ", "- a\n"),
    ] {
        let r = |s: &str| s.repeat(4);
        out.push(format!("{head}{}", r(&format!("{pre}$$\n"))));
        out.push(format!("{head}{}", r(&format!("{pre}$$x$$\n"))));
        out.push(format!("{head}{}", r(&format!("{pre}$$\n{pre}x\n"))));
        out.push(format!("{head}{}", r("$$\n")));
        out.push(r(&format!("{pre}$$\n{pre}\n{pre}$$\n{pre}a\n")));
        out.push(format!("{head}{}", r(&format!("{pre}$$\n{pre}===\n"))));
        out.push(format!("{head}{}", r(&format!("{pre}$$\n{pre}---\n"))));
        out.push(format!("{head}{}", r(&format!("{pre}$$\n{pre}x $$\n"))));
        out.push(r(&format!("{pre}$$ a\n{pre}b\n{pre}$$\n")));
        out.push(format!("{head}{}", r(&format!("{pre}$$x\n{pre}$$\n"))));
        out.push(r(&format!("{pre}```\n{pre}$$\n{pre}a\n")));
        out.push(r(&format!("{pre}<?\n{pre}$$\n{pre}?>\n")));
    }
    out.push("$$ a\nb\n$$\n".repeat(16));
    out.push("  $$\n>\nx$$\n# $$\n- a\na $$\n\n$$\n> ===\n\t$$\n---\n\n# $$\n1. $$\n$$\n===\n# $$\n> $$\n    $$\n```\n---\n---\nx\n$$x$$\na $$\n>\n\\$$\n- a\n  ---\n<?\n- ===\n<?\n> a\n?>\n===\n<div>\n".into());
    out.push("- ===\n---\n$$x$$\n  $$\n[a]: b\n> $$\n- a\n- a\n$$x\n> ===\n> $$\n> > $$\n$$x\n```\n> $$\n- $$\n    $$\n1. $$\na\n\n   $$\n?>\n===\nx\n?>\n1. $$\n- a\n?>\n> - $$\n> > $$\n$$\n  ---\n  a\n- a\n".into());
    out.push(item_staircase(8));
    out.push(quote_staircase(8));
    out.push(overshoot_document(
        "> ",
        "> a\n>\n",
        "> $$\n> x\n> $$\n>\n",
        300,
    ));
    out.push(overshoot_document("", "a\n\n", "$$\nx\n$$\n\n", 300));
    for unit in DENSE_MATH {
        out.push(unit.repeat(3));
    }
    out
}

fn restart_cases(rng: &mut Rng) -> Vec<(String, usize)> {
    let mut texts: Vec<(String, usize)> = REGRESSIONS
        .iter()
        .chain(DEFINITION_REGRESSIONS)
        .map(|&(t, w)| (t.to_owned(), w))
        .collect();
    for _ in 0..500 {
        let text = hunt_document(&mut |n| rng.below(n), true);
        let window = [1, 2, 5, 8, 16, 40, usize::MAX][rng.below(7)];
        texts.push((text, window));
    }
    for shape in hunted_shapes() {
        for window in [1, 8, 64, usize::MAX] {
            texts.push((shape.clone(), window));
        }
    }
    for _ in 0..1500 {
        let mut text = String::new();
        for _ in 0..rng.below(40) {
            text.push_str(RESTART_FRAGMENTS[rng.below(RESTART_FRAGMENTS.len())]);
        }
        let window = [1, 2, 5, 8, 16, 40, usize::MAX][rng.below(7)];
        texts.push((text, window));
    }
    texts
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Force {
    None,
    Refuse,
    OldRule,
    Capped,
}

fn forced_cases() -> Vec<(String, usize, Force)> {
    let mut cases = Vec::new();
    let texts = DENSE_MATH
        .iter()
        .map(|u| u.repeat(4))
        .chain([definition_shape(8)])
        .chain(DEFINITION_REGRESSIONS.iter().map(|&(t, _)| t.to_owned()));
    for text in texts {
        for window in [1, 7, 64] {
            cases.push((text.clone(), window, Force::Refuse));
            cases.push((text.clone(), window, Force::OldRule));
        }
    }
    for lines in [8, 16] {
        cases.push((capped_staircase(lines), 16 * 1024, Force::Capped));
    }
    cases
}

#[test]
#[ignore = "needs the Lean toolchain; run with --ignored"]
fn lean_model_matches_rust() {
    let lean_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let lake = std::env::var("LAKE").unwrap_or_else(|_| "lake".to_owned());
    let status = Command::new(&lake)
        .arg("build")
        .current_dir(&lean_dir)
        .status()
        .expect("lake runs");
    assert!(status.success(), "lake build failed");
    let mut rng = Rng(0x5eed_1234_abcd_0001);
    let mut cases = Vec::new();
    while cases.len() < 4000 {
        cases.extend(splice_case(&mut rng));
    }
    for _ in 0..2000 {
        cases.push(document_case(&mut rng));
    }
    let mut broken = Vec::new();
    let mut forced = 0;
    for (text, window, kind) in restart_cases(&mut rng)
        .into_iter()
        .map(|(t, w)| (t, w, Force::None))
        .chain(forced_cases())
    {
        let case = match kind {
            Force::None | Force::Capped => restart_case(&text, window),
            Force::Refuse => restart_case_with(&text, window, |p| p.refuse_restarts()),
            Force::OldRule => restart_case_with(&text, window, |p| p.use_old_restart_rule()),
        };
        let trusted = [
            "check_sound",
            "check_ref",
            "clean_unique",
            "exact_settle",
            "exact_keep",
            "exact_commit",
            "oracle is not a function",
            "chunk",
        ];
        let failures: Vec<&String> = match kind {
            Force::None => case.failures.iter().collect(),
            _ => case
                .failures
                .iter()
                .filter(|f| {
                    trusted.iter().any(|t| f.starts_with(t))
                        || (kind != Force::Capped
                            && f.as_str() == "output differs from sequential masking")
                })
                .collect(),
        };
        if kind != Force::None {
            forced += usize::from(case.failures.iter().any(|f| f.starts_with("phase_b: ")));
        }
        if !failures.is_empty() {
            broken.push(format!("{text:?} window {window}: {failures:?}"));
        }
        cases.push(Case {
            question: case.question,
            expected: case.expected,
            label: format!("{text:?} window {window}"),
        });
    }
    assert!(
        broken.is_empty(),
        "laws failed on {} traces:\n{}",
        broken.len(),
        broken.join("\n")
    );
    let mut child = Command::new(lean_dir.join(".lake/build/bin/strata-parse-model"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("the Lean model starts");
    let mut stdin = child.stdin.take().expect("stdin is piped");
    let questions: String = cases.iter().map(|c| format!("{}\n", c.question)).collect();
    let writer = std::thread::spawn(move || {
        stdin
            .write_all(questions.as_bytes())
            .expect("the Lean model reads its input");
    });
    let stdout = child.stdout.take().expect("stdout is piped");
    let answers: Vec<String> = BufReader::new(stdout)
        .lines()
        .map(|l| l.expect("the Lean model writes lines"))
        .collect();
    writer.join().expect("the writer thread finishes");
    assert!(child.wait().expect("the Lean model exits").success());
    assert_eq!(answers.len(), cases.len());
    let splices = cases.iter().filter(|c| c.question.starts_with('S')).count();
    let replays = cases.iter().filter(|c| c.question.starts_with('R')).count();
    for (case, answer) in cases.iter().zip(&answers) {
        assert_eq!(
            answer.trim_end(),
            case.expected.trim_end(),
            "{}\n{}",
            case.label,
            case.question
        );
    }
    assert!(forced > 0);
    println!("{forced} replays ran exact reparsing");
    println!(
        "{} cases ({splices} splices, {replays} restart replays, {} documents) agree",
        cases.len(),
        cases.len() - splices - replays
    );
}
