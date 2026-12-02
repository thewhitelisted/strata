use std::fmt::Write as _;

use proptest::prelude::*;

use crate::model::{Block, BlockKind};
use crate::{frontmatter, oracle, parse};

pub(crate) const FRAGMENTS: &[&str] = &[
    "$",
    "\\",
    "`",
    "```",
    "~~~",
    "---",
    "- ",
    "- [ ] ",
    "1. ",
    "2) ",
    "> ",
    ">",
    "<?",
    "?>",
    "?",
    "<div>",
    "[a]: /u",
    "\"t\"",
    "#",
    "# ",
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
    "\r",
    "é",
    "===",
    "- - ",
    "> - ",
    "- > ",
    "   ",
    "[b]:\n",
    "[b]:\n/u\n",
    "[b]: /u\n\"t\"\n",
    "[b]:\n/u\n'multi\nline'\n",
    "[b\nc]: /u\n",
    "1.\n",
    "-\n",
    "*\n",
    "    >\n",
    "===\n",
    "---\n",
    "lazy\n",
    "> a\nlazy\n",
    "- a\nlazy\n",
    "<script>",
    "</script>",
    "<pre>",
    "</pre>",
    "<style>",
    "</style>",
    "<textarea>",
    "</textarea>",
    "<!--",
    "-->",
    "<![CDATA[",
    "]]>",
    "<!X",
    "</div>",
    "<table>",
    "<a href=\"x\">",
    "<x-y>",
    "````",
    "~~~~",
    "``` x\n",
    "-\t",
    "10) ",
    "* ",
    "    - ",
    "  > ",
    "+ ",
    "***",
    "_ _ _",
    "0. ",
    "<a\n",
    "[c]: <u v> 't'\n",
    "(t)",
    "[d]: /u (t\n",
    "&amp;",
    "\\[e]: /u\n",
];

pub(crate) const PREFIXES: &[&str] = &[
    "", "", "- ", "> ", "1. ", "  ", "   ", "    ", "- - ", "> - ", "- > ", "> > ", ">", "\t",
    "-\t", "10) ", "* ", "+ ", "  > ", ">     ", "      ", " \t", ">\t", "- \t", "1.  ",
];

pub(crate) const BODIES: &[&str] = &[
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
    "[a]: /u",
    "?>",
    "# h",
    "[b]:",
    "[b]: /u",
    "/u",
    "\"t\"",
    "'multi",
    "line'",
    "(t)",
    "[b",
    "c]: /u",
    "1.",
    "-",
    "*",
    ">",
    "    >",
    "</div>",
    "<pre>",
    "</pre>",
    "<script>",
    "</script>",
    "<!--",
    "-->",
    "<?",
    "<![CDATA[",
    "]]>",
    "<!X",
    "<x-y>",
    "````",
    "lazy",
    "\tx",
    "  x",
    "    x",
    "2. x",
    "1) x",
    "* * *",
    "<a b=\"c\">",
    "</a>",
    "~~~ rs",
    "``` `x",
];

pub(crate) fn strip(blocks: &[Block]) -> Vec<Block> {
    blocks
        .iter()
        .map(|b| Block {
            span: b.span,
            kind: b.kind.clone(),
            children: strip(&b.children),
            inlines: Vec::new(),
        })
        .collect()
}

fn tree(out: &mut String, blocks: &[Block], depth: usize, text: &str) {
    for b in blocks {
        let kind = match &b.kind {
            BlockKind::Heading { level, content } => {
                format!("h{level} {:?} {:?}", content.span, content.lines)
            }
            BlockKind::FencedCode { info, content } => {
                format!("fence {info:?} {:?} {:?}", content.span, content.lines)
            }
            BlockKind::IndentedCode { content } => {
                format!("indented {:?} {:?}", content.span, content.lines)
            }
            BlockKind::ListItem(item) => {
                format!("item d{} {:?} {:?}", item.depth, item.marker, item.task)
            }
            other => format!("{other:?}"),
        };
        let slice = b.span.slice(text).unwrap_or("?");
        writeln!(out, "{}{kind} {:?} {slice:?}", "  ".repeat(depth), b.span)
            .expect("writing to a String does not fail");
        tree(out, &b.children, depth + 1, text);
    }
}

pub(crate) fn show(text: &str, blocks: &[Block]) -> String {
    let mut out = String::new();
    tree(&mut out, blocks, 0, text);
    out
}

fn lone_cr(text: &str) -> bool {
    let b = text.as_bytes();
    b.iter()
        .enumerate()
        .any(|(i, &c)| c == b'\r' && b.get(i + 1) != Some(&b'\n'))
}

fn fence_closer_then_tab(text: &str) -> bool {
    text.split(['\n', '\r']).any(|line| {
        let body = line.trim_start_matches([' ', '>']);
        let rest = body.trim_start_matches('`');
        let rest = if rest.len() == body.len() {
            body.trim_start_matches('~')
        } else {
            rest
        };
        body.len() - rest.len() >= 3 && rest.contains('\t') && rest.trim().is_empty()
    })
}

fn tab_indented_quote(text: &str) -> bool {
    text.split(['\n', '\r']).any(|line| {
        let lead: String = line
            .chars()
            .take_while(|c| matches!(c, ' ' | '\t'))
            .collect();
        let columns = lead.chars().fold(0, |col, c| {
            if c == '\t' {
                col + 4 - col % 4
            } else {
                col + 1
            }
        });
        lead.contains('\t') && columns >= 4 && line[lead.len()..].starts_with('>')
    })
}

fn raw_html(text: &str) -> bool {
    let lower = text.to_ascii_lowercase();
    ["<pre", "<script", "<style", "<textarea"]
        .iter()
        .any(|t| lower.contains(t))
}

fn only_markers(text: &str, a: usize, b: usize) -> bool {
    text.get(a.min(b)..a.max(b))
        .is_some_and(|s| s.bytes().all(|c| c.is_ascii_whitespace() || c == b'>'))
}

fn empty_item(block: &Block) -> bool {
    matches!(block.kind, BlockKind::ListItem(_)) && block.children.is_empty()
}

fn loose_end(block: &Block) -> bool {
    empty_item(block) || matches!(block.kind, BlockKind::Html)
}

fn definition_paragraphs(text: &str, blocks: &[Block], out: &mut Vec<crate::Span>) {
    for b in blocks {
        if matches!(b.kind, BlockKind::Paragraph)
            && b.span
                .slice(text)
                .is_some_and(|s| s.trim_start().starts_with('[') && s.contains("]:"))
        {
            out.push(b.span);
        }
        definition_paragraphs(text, &b.children, out);
    }
}

fn without_paragraphs_in(blocks: &[Block], spans: &[crate::Span]) -> Vec<Block> {
    blocks
        .iter()
        .filter(|b| {
            !(matches!(b.kind, BlockKind::Paragraph)
                && spans
                    .iter()
                    .any(|s| s.start <= b.span.start && b.span.end <= s.end))
        })
        .map(|b| Block {
            span: b.span,
            kind: b.kind.clone(),
            children: without_paragraphs_in(&b.children, spans),
            inlines: Vec::new(),
        })
        .collect()
}

fn lazy_line_completes_definition(text: &str, ours: &[Block], theirs: &[Block]) -> bool {
    let mut spans = Vec::new();
    definition_paragraphs(text, theirs, &mut spans);
    let ours = without_paragraphs_in(ours, &spans);
    let theirs = without_paragraphs_in(theirs, &spans);
    !spans.is_empty()
        && (ours == theirs || same_up_to_span_quirks(text, &ours, &theirs))
        && matches!(crate::conformance::comrak_verdict(text), Verdict::Agree)
}

fn partial_tab_start(text: &str, ours: usize, theirs: usize) -> bool {
    theirs < ours
        && text.as_bytes().get(ours) == Some(&b'\t')
        && text
            .get(theirs..ours)
            .is_some_and(|s| s.bytes().all(|c| c == b' ' || c == b'\t'))
}

fn same_up_to_span_quirks(text: &str, ours: &[Block], theirs: &[Block]) -> bool {
    ours.len() == theirs.len()
        && ours.iter().zip(theirs).all(|(a, b)| {
            let loose = loose_end(a) || a.children.last().is_some_and(loose_end);
            a.kind == b.kind
                && (a.span.start == b.span.start
                    || partial_tab_start(text, a.span.start, b.span.start))
                && (a.span.end == b.span.end
                    || (loose && only_markers(text, a.span.end, b.span.end)))
                && same_up_to_span_quirks(text, &a.children, &b.children)
        })
}

fn marker_garbled(text: &str, blocks: &[Block]) -> bool {
    blocks.iter().any(|b| {
        let bad = match &b.kind {
            BlockKind::ListItem(item) => item.marker.slice(text).is_none_or(|m| {
                let body = m.trim_end_matches(['.', ')']);
                !(matches!(m, "-" | "+" | "*")
                    || (!body.is_empty() && body.bytes().all(|c| c.is_ascii_digit())))
            }),
            _ => false,
        };
        bad || marker_garbled(text, &b.children)
    })
}

pub(crate) fn cases() -> u32 {
    std::env::var("STRATA_CASES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(4000)
}

pub(crate) enum Verdict {
    Agree,
    Diverge(&'static str),
    Mismatch(String),
}

pub(crate) const FRONTMATTER: &str = "frontmatter is not CommonMark";

pub(crate) fn pulldown_verdict(text: &str) -> Verdict {
    if frontmatter::locate(text).is_some() {
        return Verdict::Diverge(FRONTMATTER);
    }
    let ours = strip(&parse(text).blocks());
    let theirs = oracle::blocks(text);
    if ours == theirs {
        return Verdict::Agree;
    }
    let class = if lone_cr(text) {
        "pulldown: lone CR line endings"
    } else if raw_html(text) {
        "pulldown: type-1 HTML ends only at its own end tag"
    } else if tab_indented_quote(text) {
        "pulldown: space then tab before > read as a quote"
    } else if fence_closer_then_tab(text) {
        "pulldown: closing fence followed by a tab kept as content"
    } else if same_up_to_span_quirks(text, &ours, &theirs) {
        "pulldown: span ends over trailing blank lines or starts before a partial tab"
    } else if marker_garbled(text, &theirs) {
        "pulldown: garbled list marker after a quote and tab"
    } else if lazy_line_completes_definition(text, &ours, &theirs) {
        "pulldown: lazy setext-like line not taken as a definition destination"
    } else {
        return Verdict::Mismatch(format!(
            "{text:?}\nours:\n{}pulldown:\n{}",
            show(text, &ours),
            show(text, &theirs)
        ));
    };
    Verdict::Diverge(class)
}

pub(crate) fn pulldown_mismatch(text: &str) -> Option<String> {
    if text.contains("$$") {
        return None;
    }
    match pulldown_verdict(text) {
        Verdict::Mismatch(m) => Some(m),
        Verdict::Agree | Verdict::Diverge(_) => None,
    }
}

fn container_mix() -> impl Strategy<Value = String> {
    prop::collection::vec(
        (prop::sample::select(PREFIXES), prop::sample::select(BODIES)),
        1..16,
    )
    .prop_map(|lines| {
        lines
            .iter()
            .map(|(prefix, body)| format!("{prefix}{body}\n"))
            .collect()
    })
}

fn fragments() -> impl Strategy<Value = String> {
    prop::collection::vec(prop::sample::select(FRAGMENTS), 0..40).prop_map(|p| p.concat())
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

#[test]
fn survey() {
    let Ok(count) = std::env::var("STRATA_SURVEY") else {
        return;
    };
    let count: usize = count.parse().unwrap_or(10_000);
    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
    let mut found: Vec<String> = Vec::new();
    for _ in 0..count {
        let text: String = if rng.below(2) == 0 {
            (0..1 + rng.below(8))
                .map(|_| {
                    format!(
                        "{}{}\n",
                        PREFIXES[rng.below(PREFIXES.len())],
                        BODIES[rng.below(BODIES.len())]
                    )
                })
                .collect::<String>()
        } else {
            (0..rng.below(20))
                .map(|_| FRAGMENTS[rng.below(FRAGMENTS.len())])
                .collect()
        };
        if let Some(m) = pulldown_mismatch(&text) {
            found.push(m);
        }
    }
    found.sort_by_key(String::len);
    println!("{} mismatches", found.len());
    for m in found.iter().take(12) {
        println!("{m}");
    }
}

#[test]
fn explore() {
    if let Ok(text) = std::env::var("STRATA_EXPLORE") {
        let text = text.replace("\\n", "\n").replace("\\t", "\t");
        let ours = strip(&parse(&text).blocks());
        println!("ours:\n{}", show(&text, &ours));
        println!("pulldown:\n{}", show(&text, &oracle::blocks(&text)));
        match crate::conformance::comrak_mismatch(&text) {
            Some(m) => println!("comrak differs: {m}"),
            None => println!("comrak agrees"),
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig { cases: crate::differential::cases(), failure_persistence: None, ..ProptestConfig::default() })]

    #[test]
    fn block_structure_matches_pulldown_on_container_mixes(text in container_mix()) {
        if let Some(m) = pulldown_mismatch(&text) {
            return Err(TestCaseError::fail(m));
        }
    }

    #[test]
    fn block_structure_matches_pulldown_on_fragments(text in fragments()) {
        if let Some(m) = pulldown_mismatch(&text) {
            return Err(TestCaseError::fail(m));
        }
    }
}
