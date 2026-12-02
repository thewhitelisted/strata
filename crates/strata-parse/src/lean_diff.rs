use std::fmt::Write as _;
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};

use crate::block::{Event, Leaf, State, describe, step};
use crate::differential::FRAGMENTS;
use crate::{Edit, parse, reparse, splice_parts};

const STEP_PREFIXES: &[&str] = &[
    "", "", "- ", "> ", "1. ", "  ", "   ", "    ", "- - ", "> - ", "- > ", "> > ", ">", "\t",
    "-\t", "10) ", "* ", "+ ", "  > ", ">     ", "      ", " \t", ">\t", "1.  ", "2) ",
];

const STEP_BODIES: &[&str] = &[
    "x",
    "x",
    "===",
    "---",
    "",
    "",
    "```",
    "~~~",
    "- x",
    "> x",
    "<div>",
    "</div>",
    "<!--",
    "-->",
    "# h",
    "1.",
    "-",
    "*",
    ">",
    "    >",
    "````",
    "lazy",
    "\tx",
    "  x",
    "    x",
    "2. x",
    "1) x",
    "* * *",
    "$$",
    "$$",
    "$$ x",
    "x $$",
    "$$x$$",
    "$$$$",
    "\\$$",
    "``` `x",
    "~~~ rs",
    "é",
    "$$ a $$ b",
    "<div> x -->",
    "<!-- a -->",
    "$$a\\$$b$$",
    "$div",
    "xdiv",
];

const EVENT_BODIES: &[&str] = &[
    "<pre>",
    "</pre>",
    "<script>x</script>",
    "<?php",
    "?>",
    "<!DOCTYPE html>",
    "<![CDATA[",
    "]]>",
    "<a href=\"x\">",
    "<a href='x' b=c>",
    "</a>",
    "<x y/>",
    "<x y = z>",
    "<a>b",
    "<DIV class=x>",
    "<textarea",
    "[a]: /u",
    "[a]:",
    "/u \"t\"",
    "\"t\"",
    "'t' x",
    "[a]: /u 't'",
    "[a]",
    "[a]: <u> (t)",
    "[a b]: (x(y)) \"t",
    "[a]: u\\)",
    "# h #",
    "## h ##  ",
    "###",
    "#7",
    "```rs  ",
    "~~~~",
    "=",
    "- - -",
    "***",
    "_ _ _",
    "1) x",
    "   ```",
    "\t\tx",
    "é$$",
    "$$ é $$",
    "x ``` y",
    "$$ x $$ ",
    "x $$ y $$",
];

fn project(state: &State) -> String {
    let mut out = describe(state);
    if let Leaf::Paragraph(d) = state.leaf {
        out.push_str(&d.describe());
    }
    out
}

fn char_at(line: &str, byte: usize) -> String {
    line.get(..byte)
        .map_or_else(|| format!("?{byte}"), |p| p.chars().count().to_string())
}

fn show_event(line: &str, e: &Event) -> String {
    let c = |b: usize| char_at(line, b);
    match *e {
        Event::Close => "C".to_owned(),
        Event::Quote(a) => format!("Q:{}", c(a)),
        Event::List(p, o) => format!("L:{}:{}", c(p), u8::from(o)),
        Event::Item(p, a, e) => format!("I:{}:{}:{}", c(p), c(a), c(e)),
        Event::Para(a, l) => format!("P:{}:{}", c(a), c(l)),
        Event::ParaLine(a, l) => format!("PL:{}:{}", c(a), c(l)),
        Event::Setext(lv) => format!("S:{lv}"),
        Event::Atx(a, lv, s, e) => format!("A:{}:{lv}:{}:{}", c(a), c(s), c(e)),
        Event::Rule(a) => format!("R:{}", c(a)),
        Event::Fence(a, Some((s, e))) => format!("F:{}:{}:{}", c(a), c(s), c(e)),
        Event::Fence(a, None) => format!("F:{}:-", c(a)),
        Event::Code(s, l, sh) => format!("K:{}:{}:{}", c(s), c(l), u8::from(sh)),
        Event::Blank => "B".to_owned(),
        Event::FenceEnd => "FE".to_owned(),
        Event::Indented(s, l) => format!("IN:{}:{}", c(s), c(l)),
        Event::Math(a) => format!("M:{}", c(a)),
        Event::MathLine(s, e) => format!("ML:{}:{}", c(s), c(e)),
        Event::MathEnd(a) => format!("ME:{}", c(a)),
        Event::Html(a) => format!("H:{}", c(a)),
        Event::HtmlEnd => "HE".to_owned(),
        Event::Limit(a) => format!("X:{}", c(a)),
    }
}

fn encode(tag: &str, lines: &[String]) -> String {
    let mut question = format!("{tag} {}", lines.len());
    for (i, line) in lines.iter().enumerate() {
        if i > 0 {
            question.push_str(" 10");
        }
        for ch in line.chars() {
            write!(question, " {}", u32::from(ch)).expect("writing to a String");
        }
    }
    question
}

fn event_case(rng: &mut Rng) -> Case {
    let lines: Vec<String> = (0..1 + rng.below(10))
        .map(|_| {
            let body = if rng.below(2) == 0 {
                EVENT_BODIES[rng.below(EVENT_BODIES.len())]
            } else {
                STEP_BODIES[rng.below(STEP_BODIES.len())]
            };
            format!("{}{body}", STEP_PREFIXES[rng.below(STEP_PREFIXES.len())])
        })
        .collect();
    let mut state = State::default();
    let mut shown = Vec::new();
    for line in &lines {
        let (next, events) = step(&state, line);
        let evs: Vec<String> = events.iter().map(|e| show_event(line, e)).collect();
        shown.push(format!("{}={}", project(&next), evs.join(",")));
        state = next;
    }
    Case {
        question: encode("E", &lines),
        expected: shown.join(" "),
        label: format!("{lines:?}"),
    }
}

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

struct Case {
    question: String,
    expected: String,
    label: String,
}

fn step_case(rng: &mut Rng) -> Case {
    let lines: Vec<String> = (0..1 + rng.below(10))
        .map(|_| {
            format!(
                "{}{}",
                STEP_PREFIXES[rng.below(STEP_PREFIXES.len())],
                STEP_BODIES[rng.below(STEP_BODIES.len())]
            )
        })
        .collect();
    let mut state = State::default();
    let mut states = vec![project(&state)];
    for line in &lines {
        state = step(&state, line).0;
        states.push(project(&state));
    }
    Case {
        question: encode("T", &lines),
        expected: states.join(" "),
        label: format!("{lines:?}"),
    }
}

fn spans(blocks: &[crate::Block]) -> String {
    blocks
        .iter()
        .map(|b| format!("{} {}", b.span.start, b.span.end))
        .collect::<Vec<_>>()
        .join(" ")
}

fn boundaries(text: &str) -> Vec<usize> {
    text.char_indices()
        .map(|(i, _)| i)
        .chain([text.len()])
        .collect()
}

fn fragment_text(rng: &mut Rng) -> String {
    (0..rng.below(30))
        .map(|_| FRAGMENTS[rng.below(FRAGMENTS.len())])
        .collect::<String>()
        + &"$$\nx\n".repeat(rng.below(2))
}

fn splice_case(rng: &mut Rng) -> Option<Case> {
    let old = fragment_text(rng);
    let bounds = boundaries(&old);
    let a = bounds[rng.below(bounds.len())];
    let b = bounds[rng.below(bounds.len())];
    let (start, old_end) = (a.min(b), a.max(b));
    let insert = ["", "a", "\n", "$$", "> ", "- ", "```\n", "\n\n"][rng.below(8)];
    let new = format!("{}{insert}{}", &old[..start], &old[old_end..]);
    let edit = Edit {
        start,
        old_end,
        new_end: start + insert.len(),
    };
    let previous = parse(&old);
    let parts = splice_parts(&previous, &new, edit)?;
    let result = reparse(&previous, &new, edit).ok()?.document.blocks();
    let old_blocks = previous.blocks();
    let mut question = format!(
        "S {} {} {} {} {} {}",
        edit.new_end,
        edit.old_end,
        parts.keep,
        u8::from(parts.resume.is_some()),
        parts.resume.unwrap_or(0),
        old_blocks.len()
    );
    for b in &old_blocks {
        write!(question, " {} {}", b.span.start, b.span.end).expect("writing to a String");
    }
    write!(question, " {}", parts.fresh.len()).expect("writing to a String");
    for s in &parts.fresh {
        write!(question, " {} {}", s.start, s.end).expect("writing to a String");
    }
    Some(Case {
        question,
        expected: format!("blocks {}", spans(&result)),
        label: format!("{old:?} -> {new:?}"),
    })
}

fn document_case(rng: &mut Rng) -> Case {
    let text = fragment_text(rng);
    let doc = parse(&text);
    let mut question = format!("D {}", text.len());
    for b in doc.blocks() {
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
    for _ in 0..20_000 {
        cases.push(step_case(&mut rng));
    }
    let mut splices = 0;
    while splices < 4000 {
        if let Some(case) = splice_case(&mut rng) {
            cases.push(case);
            splices += 1;
        }
    }
    for _ in 0..2000 {
        cases.push(document_case(&mut rng));
    }
    for _ in 0..20_000 {
        cases.push(event_case(&mut rng));
    }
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
    for (case, answer) in cases.iter().zip(&answers) {
        assert_eq!(
            answer.trim_end(),
            case.expected.trim_end(),
            "{}\n{}",
            case.label,
            case.question
        );
    }
    let steps = cases.iter().filter(|c| c.question.starts_with('T')).count();
    let events = cases.iter().filter(|c| c.question.starts_with('E')).count();
    let stopped = cases
        .iter()
        .filter(|c| c.question.starts_with("S ") && c.question.split(' ').nth(4) == Some("1"))
        .count();
    println!(
        "{} cases agree: {steps} step traces, {events} event traces, {splices} splices ({stopped} converged), {} documents",
        cases.len(),
        cases.len() - steps - events - splices
    );
}
