use proptest::prelude::*;

use crate::differential::{BODIES, FRONTMATTER, PREFIXES, Verdict, show, strip};
use crate::model::{Block, BlockKind};
use crate::{frontmatter, oracle, parse};

#[derive(Debug, PartialEq, Eq)]
enum Shape {
    Paragraph,
    Heading(u8),
    Quote,
    List(bool),
    Item,
    Code,
    Html,
    Rule,
    Math(bool),
}

#[derive(Debug, PartialEq, Eq)]
struct Skeleton {
    shape: Shape,
    start: usize,
    last_line: usize,
    math: Option<String>,
    children: Vec<Skeleton>,
}

struct Lines {
    starts: Vec<usize>,
}

impl Lines {
    fn new(text: &str) -> Self {
        let mut starts = vec![0];
        let mut pos = 0;
        while pos < text.len() {
            pos = crate::lines::next_line_start(text, pos);
            starts.push(pos);
        }
        Self { starts }
    }

    fn line_of(&self, byte: usize) -> usize {
        self.starts
            .partition_point(|&s| s <= byte)
            .saturating_sub(1)
    }

    fn byte(&self, line: usize, column: usize) -> usize {
        self.starts
            .get(line.saturating_sub(1))
            .copied()
            .unwrap_or(0)
            + column.saturating_sub(1)
    }
}

fn first_text(text: &str, start: usize, end: usize) -> usize {
    let b = text.as_bytes();
    (start..end.min(b.len()))
        .find(|&i| !b[i].is_ascii_whitespace())
        .unwrap_or(start)
}

fn last_text_line(text: &str, lines: &Lines, start: usize, end: usize) -> usize {
    let b = text.as_bytes();
    let last = (start..end.min(b.len()))
        .rev()
        .find(|&i| !b[i].is_ascii_whitespace() && b[i] != b'>')
        .unwrap_or(start);
    lines.line_of(last)
}

fn math_text(content: &str) -> String {
    content
        .trim()
        .lines()
        .map(str::trim_start)
        .collect::<Vec<_>>()
        .join("\n")
}

fn our_skeleton(text: &str, lines: &Lines, blocks: &[Block]) -> Vec<Skeleton> {
    blocks
        .iter()
        .filter_map(|b| {
            let (shape, math) = match &b.kind {
                BlockKind::Paragraph => (Shape::Paragraph, None),
                BlockKind::Heading { level, .. } => (Shape::Heading(*level), None),
                BlockKind::BlockQuote => (Shape::Quote, None),
                BlockKind::List { ordered } => (Shape::List(*ordered), None),
                BlockKind::ListItem(_) => (Shape::Item, None),
                BlockKind::FencedCode { .. } | BlockKind::IndentedCode { .. } => {
                    (Shape::Code, None)
                }
                BlockKind::Html => (Shape::Html, None),
                BlockKind::ThematicBreak => (Shape::Rule, None),
                BlockKind::DisplayMath { content, closed } => (
                    Shape::Math(*closed),
                    Some(math_text(&content.text(text).unwrap_or_default())),
                ),
                BlockKind::LinkDefinitions
                | BlockKind::Frontmatter(_)
                | BlockKind::NestingLimit => return None,
            };
            Some(Skeleton {
                shape,
                start: first_text(text, b.span.start, b.span.end),
                last_line: last_text_line(text, lines, b.span.start, b.span.end),
                math,
                children: our_skeleton(text, lines, &b.children),
            })
        })
        .collect()
}

fn comrak_skeleton<'a>(
    text: &str,
    lines: &Lines,
    node: &'a comrak::nodes::AstNode<'a>,
) -> Vec<Skeleton> {
    use comrak::nodes::{ListType, NodeValue};
    node.children()
        .filter_map(|child| {
            let data = child.data();
            let (shape, math) = match &data.value {
                NodeValue::Paragraph => (Shape::Paragraph, None),
                NodeValue::Heading(h) => (Shape::Heading(h.level), None),
                NodeValue::BlockQuote => (Shape::Quote, None),
                NodeValue::List(l) => (Shape::List(l.list_type == ListType::Ordered), None),
                NodeValue::Item(_) => (Shape::Item, None),
                NodeValue::CodeBlock(_) => (Shape::Code, None),
                NodeValue::HtmlBlock(_) => (Shape::Html, None),
                NodeValue::ThematicBreak(_) => (Shape::Rule, None),
                NodeValue::MathBlock(m) => (Shape::Math(m.closed), Some(math_text(&m.literal))),
                _ => return None,
            };
            let pos = data.sourcepos;
            let start = lines.byte(pos.start.line, pos.start.column);
            let end = (lines.byte(pos.end.line, pos.end.column) + 1).max(start + 1);
            Some(Skeleton {
                shape,
                start: first_text(text, start, end),
                last_line: last_text_line(text, lines, start, end),
                math,
                children: comrak_skeleton(text, lines, child),
            })
        })
        .collect()
}

fn spaces_after_empty_item(text: &str) -> bool {
    let lines: Vec<&str> = text.split('\n').collect();
    lines.windows(2).any(|w| {
        let marker = w[0]
            .trim_end()
            .rsplit([' ', '\t', '>'])
            .next()
            .unwrap_or("");
        let is_marker = matches!(marker, "-" | "+" | "*")
            || (marker.len() > 1
                && marker.ends_with(['.', ')'])
                && marker[..marker.len() - 1]
                    .bytes()
                    .all(|c| c.is_ascii_digit()));
        is_marker && !w[1].is_empty() && w[1].trim().is_empty()
    })
}

fn raw_end_tag(text: &str) -> bool {
    let lower = text.to_ascii_lowercase();
    ["</pre", "</script", "</style", "</textarea"]
        .iter()
        .any(|t| lower.contains(t))
}

fn same_but_last_lines(ours: &[Skeleton], theirs: &[Skeleton]) -> bool {
    ours.len() == theirs.len()
        && ours.iter().zip(theirs).all(|(a, b)| {
            a.shape == b.shape
                && a.start == b.start
                && a.math == b.math
                && same_but_last_lines(&a.children, &b.children)
        })
}

fn line_starts(text: &str) -> Vec<usize> {
    std::iter::once(0)
        .chain(text.match_indices('\n').map(|(i, _)| i + 1))
        .filter(|&s| s < text.len())
        .collect()
}

fn after_markers(text: &str, start: usize) -> &str {
    let line = &text[start..];
    let line = &line[..line.find('\n').unwrap_or(line.len())];
    line.trim_start_matches([' ', '\t', '>'])
}

fn has_tag_line(text: &str) -> bool {
    line_starts(text).iter().any(|&s| {
        let rest = after_markers(text, s);
        rest.starts_with('<')
            && crate::scan::html_start(rest.as_bytes(), 0, true) == Some(crate::scan::Html::Tag)
    })
}

fn tag_line_inside_paragraph(text: &str, blocks: &[Block]) -> bool {
    let starts = line_starts(text);
    fn paragraphs(blocks: &[Block], out: &mut Vec<crate::Span>) {
        for b in blocks {
            if matches!(b.kind, BlockKind::Paragraph) {
                out.push(b.span);
            }
            paragraphs(&b.children, out);
        }
    }
    let mut spans = Vec::new();
    paragraphs(blocks, &mut spans);
    starts.iter().any(|&s| {
        let rest = after_markers(text, s);
        rest.starts_with('<')
            && crate::scan::html_start(rest.as_bytes(), 0, true) == Some(crate::scan::Html::Tag)
            && spans.iter().any(|p| p.start < s && s < p.end)
    })
}

fn rule_after_definitions(text: &str, blocks: &[Block]) -> bool {
    let starts = line_starts(text);
    blocks.iter().enumerate().any(|(k, b)| {
        let here = matches!(b.kind, BlockKind::ThematicBreak)
            && starts
                .iter()
                .rposition(|&s| s < b.span.start)
                .is_some_and(|i| {
                    let prev = starts[i];
                    !after_markers(text, prev).trim().is_empty()
                        && (k == 0
                            || matches!(blocks[k - 1].kind, BlockKind::LinkDefinitions)
                            || blocks[k - 1].span.end <= prev)
                });
        here || rule_after_definitions(text, &b.children)
    })
}

fn opener_with_content(text: &str, blocks: &[Block]) -> bool {
    blocks.iter().any(|b| {
        let here = match &b.kind {
            BlockKind::DisplayMath { content, .. } => content.lines.first().is_some_and(|l| {
                text.get(b.span.start..l.start)
                    .is_some_and(|before| !before.contains('\n'))
                    && l.slice(text).is_some_and(|s| !s.trim().is_empty())
            }),
            _ => false,
        };
        here || opener_with_content(text, &b.children)
    })
}

fn closer_after_text(text: &str, blocks: &[Block]) -> bool {
    blocks.iter().any(|b| {
        let here = match &b.kind {
            BlockKind::DisplayMath {
                content,
                closed: true,
            } => content
                .lines
                .last()
                .and_then(|l| text.get(l.end..))
                .is_some_and(|rest| rest.trim_start_matches(' ').starts_with("$$")),
            _ => false,
        };
        here || closer_after_text(text, &b.children)
    })
}

pub(crate) fn comrak_verdict(text: &str) -> Verdict {
    if frontmatter::locate(text).is_some() {
        return Verdict::Diverge(FRONTMATTER);
    }
    let blocks = parse(text).blocks();
    let lines = Lines::new(text);
    let ours = our_skeleton(text, &lines, &blocks);
    let arena = comrak::Arena::new();
    let mut options = comrak::Options::default();
    options.extension.math_dollars = true;
    options.extension.math_dollars_block = true;
    let root = comrak::parse_document(&arena, text, &options);
    let theirs = comrak_skeleton(text, &lines, root);
    if ours == theirs {
        return Verdict::Agree;
    }
    let class = if opener_with_content(text, &blocks) {
        "S1: text after the opening $$ is math content"
    } else if closer_after_text(text, &blocks) {
        "S2: a $$ ending a line with text before it closes math"
    } else if raw_end_tag(text) {
        "comrak: a raw-tag end tag starts an HTML block"
    } else if spaces_after_empty_item(text) {
        "comrak: an empty item keeps a whitespace-only line"
    } else if text.contains("]:") && same_but_last_lines(&ours, &theirs) {
        "comrak: a container's end position skips its trailing link definitions"
    } else if tag_line_inside_paragraph(text, &blocks)
        || (has_tag_line(text)
            && !text.contains("$$")
            && matches!(crate::differential::pulldown_verdict(text), Verdict::Agree))
    {
        "comrak: a type-7 HTML line interrupts a lazy paragraph"
    } else if rule_after_definitions(text, &blocks) {
        "cmark: a setext-like line after definitions stays paragraph text"
    } else {
        return Verdict::Mismatch(format!("{text:?}\nours:\n{ours:#?}\ncomrak:\n{theirs:#?}"));
    };
    Verdict::Diverge(class)
}

pub(crate) fn comrak_mismatch(text: &str) -> Option<String> {
    match comrak_verdict(text) {
        Verdict::Mismatch(m) => Some(m),
        Verdict::Agree | Verdict::Diverge(_) => None,
    }
}

const TYPE_7: &[&str] = &["<x-y>", "<a b=\"c\">", "</a>"];

const MATH_PREFIXES: &[&str] = &["", "", "", "- ", "> ", "  ", "1. ", "> > ", "- > ", "   "];

fn math_mix() -> impl Strategy<Value = String> {
    prop::collection::vec(
        (
            prop::sample::select(PREFIXES),
            prop::sample::select(MATH_PREFIXES),
            prop::sample::select(
                BODIES
                    .iter()
                    .copied()
                    .filter(|b| !b.contains('[') && !b.contains("]:") && !TYPE_7.contains(b))
                    .collect::<Vec<_>>(),
            ),
            0usize..3,
        ),
        1..16,
    )
    .prop_map(|lines| {
        lines
            .iter()
            .map(|(prefix, math_prefix, body, pick)| {
                if *pick == 0 {
                    format!("{math_prefix}$$\n")
                } else {
                    format!("{prefix}{body}\n")
                }
            })
            .collect()
    })
}

proptest! {
    #![proptest_config(ProptestConfig { cases: crate::differential::cases(), failure_persistence: None, ..ProptestConfig::default() })]

    #[test]
    fn math_blocks_match_comrak_on_container_mixes(text in math_mix()) {
        if let Some(m) = comrak_mismatch(&text) {
            return Err(TestCaseError::fail(m));
        }
    }
}

fn spec_examples() -> Vec<String> {
    include_str!("../tests/data/commonmark-0.31.2-examples.txt")
        .lines()
        .map(|line| {
            let mut out = String::new();
            let mut chars = line.chars();
            while let Some(c) = chars.next() {
                if c == '\\' {
                    match chars.next() {
                        Some('n') => out.push('\n'),
                        Some('t') => out.push('\t'),
                        Some('r') => out.push('\r'),
                        Some(other) => out.push(other),
                        None => out.push('\\'),
                    }
                } else {
                    out.push(c);
                }
            }
            out
        })
        .collect()
}

#[test]
fn commonmark_spec_examples_match_pulldown_block_structure() {
    let examples = spec_examples();
    assert_eq!(examples.len(), 652);
    let mut failures = Vec::new();
    for (i, text) in examples.iter().enumerate() {
        if frontmatter::locate(text).is_some() {
            continue;
        }
        let ours = strip(&parse(text).blocks());
        let theirs = oracle::blocks(text);
        if ours != theirs {
            failures.push(format!(
                "example {}: {text:?}\nours:\n{}pulldown:\n{}",
                i + 1,
                show(text, &ours),
                show(text, &theirs)
            ));
        }
    }
    assert!(
        failures.is_empty(),
        "{} examples differ:\n{}",
        failures.len(),
        failures.join("\n")
    );
}
