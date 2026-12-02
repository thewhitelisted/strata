use pulldown_cmark::{CodeBlockKind, Event, Options, Parser, Tag, TagEnd};

use crate::lines::{content_end, is_blank, line_start, lines, next_line_start};
use crate::model::{Block, BlockKind, Content, ListItem, Span, Task, TaskState};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RawKind {
    Paragraph,
    Heading(u8),
    BlockQuote,
    FencedCode,
    IndentedCode,
    Html,
    List(bool),
    Item,
    Rule,
}

struct Raw {
    kind: RawKind,
    start: usize,
    end: usize,
    children: Vec<Raw>,
    code_end: Option<usize>,
    lines: Vec<Span>,
    open_paragraph: bool,
}

impl Raw {
    fn new(kind: RawKind, start: usize, end: usize) -> Self {
        Self {
            kind,
            start,
            end,
            children: Vec::new(),
            code_end: None,
            lines: Vec::new(),
            open_paragraph: false,
        }
    }
}

fn block_kind(tag: &Tag) -> Option<RawKind> {
    Some(match tag {
        Tag::Paragraph => RawKind::Paragraph,
        Tag::Heading { level, .. } => RawKind::Heading(*level as u8),
        Tag::BlockQuote(_) => RawKind::BlockQuote,
        Tag::CodeBlock(CodeBlockKind::Fenced(_)) => RawKind::FencedCode,
        Tag::CodeBlock(CodeBlockKind::Indented) => RawKind::IndentedCode,
        Tag::HtmlBlock => RawKind::Html,
        Tag::List(first) => RawKind::List(first.is_some()),
        Tag::Item => RawKind::Item,
        _ => return None,
    })
}

fn is_block_end(tag: &TagEnd) -> bool {
    matches!(
        tag,
        TagEnd::Paragraph
            | TagEnd::Heading(_)
            | TagEnd::BlockQuote(_)
            | TagEnd::CodeBlock
            | TagEnd::HtmlBlock
            | TagEnd::List(_)
            | TagEnd::Item
    )
}

fn attach(stack: &mut [Raw], roots: &mut Vec<Raw>, node: Raw) {
    match stack.last_mut() {
        Some(parent) => parent.children.push(node),
        None => roots.push(node),
    }
}

fn on_inline(src: &str, stack: &mut [Raw], start: usize, end: usize) {
    let Some(top) = stack.last_mut() else {
        return;
    };
    match top.kind {
        RawKind::FencedCode | RawKind::IndentedCode | RawKind::Html => {
            if matches!(top.kind, RawKind::FencedCode | RawKind::IndentedCode) {
                top.code_end = Some(top.code_end.map_or(end, |e| e.max(end)));
            }
            let bytes = src.as_bytes();
            let mut at = start;
            while at < end {
                let stop = bytes[at..end]
                    .iter()
                    .position(|&b| b == b'\n')
                    .map_or(end, |i| at + i + 1);
                match top.lines.last_mut() {
                    Some(line) if bytes[line.end - 1] != b'\n' => line.end = stop,
                    _ => top.lines.push(Span::new(at, stop)),
                }
                at = stop;
            }
        }
        RawKind::Item => {
            if top.open_paragraph {
                if let Some(paragraph) = top.children.last_mut() {
                    paragraph.end = paragraph.end.max(end);
                }
            } else {
                let escaped = start > 0 && src.as_bytes()[start - 1] == b'\\';
                let start = start - usize::from(escaped);
                top.children.push(Raw::new(RawKind::Paragraph, start, end));
                top.open_paragraph = true;
            }
        }
        _ => {}
    }
}

fn raw_tree(src: &str) -> Vec<Raw> {
    let mut roots = Vec::new();
    let mut stack: Vec<Raw> = Vec::new();
    for (event, range) in Parser::new_ext(src, Options::empty()).into_offset_iter() {
        let (start, end) = (range.start, range.end);
        match event {
            Event::Start(tag) => match block_kind(&tag) {
                Some(kind) => {
                    if let Some(top) = stack.last_mut() {
                        top.open_paragraph = false;
                    }
                    let start = if matches!(src.as_bytes().get(start), Some(b'\n' | b'\r')) {
                        next_line_start(src, start)
                    } else {
                        start
                    };
                    stack.push(Raw::new(kind, start, end.max(start)));
                }
                None => on_inline(src, &mut stack, start, end),
            },
            Event::End(tag) if is_block_end(&tag) => {
                if let Some(mut node) = stack.pop() {
                    if let (RawKind::List(_), Some(last)) = (node.kind, node.children.last()) {
                        node.end = last.end;
                    }
                    attach(&mut stack, &mut roots, node);
                }
            }
            Event::Rule => {
                if let Some(top) = stack.last_mut() {
                    top.open_paragraph = false;
                }
                attach(&mut stack, &mut roots, Raw::new(RawKind::Rule, start, end));
            }
            _ => on_inline(src, &mut stack, start, end),
        }
    }
    while let Some(node) = stack.pop() {
        attach(&mut stack, &mut roots, node);
    }
    roots
}

pub(crate) fn blocks(src: &str) -> Vec<Block> {
    let mut out = Vec::new();
    let mut pos = 0;
    for root in raw_tree(src) {
        let start = line_start(src, root.start).max(pos);
        holes(src, pos, start, &mut out);
        let last = root.end.saturating_sub(1).max(root.start);
        let end = next_line_start(src, last).max(start);
        let mut block = convert(src, &root, 0, 0);
        block.span = Span::new(start, end);
        out.push(block);
        pos = end;
    }
    holes(src, pos, src.len(), &mut out);
    out
}

fn holes(src: &str, from: usize, to: usize, out: &mut Vec<Block>) {
    let mut run: Option<Span> = None;
    for (line, next) in lines(src, from, to) {
        if is_blank(&src[line..next]) {
            if let Some(span) = run.take() {
                out.push(leaf(span, BlockKind::LinkDefinitions));
            }
        } else {
            run = Some(Span::new(run.map_or(line, |r| r.start), next));
        }
    }
    if let Some(span) = run {
        out.push(leaf(span, BlockKind::LinkDefinitions));
    }
}

fn skip_spaces(src: &str, mut i: usize) -> usize {
    let bytes = src.as_bytes();
    while i < bytes.len() && (bytes[i] == b' ' || bytes[i] == b'\t') {
        i += 1;
    }
    i
}

fn trim_eol(src: &str, line: Span) -> Span {
    let bytes = src.as_bytes();
    let mut end = line.end;
    while end > line.start && matches!(bytes[end - 1], b'\n' | b'\r') {
        end -= 1;
    }
    Span::new(line.start, end)
}

fn convert(src: &str, raw: &Raw, items: usize, quotes: usize) -> Block {
    let span = Span::new(raw.start, raw.end);
    let children = |items, quotes| -> Vec<Block> {
        raw.children
            .iter()
            .map(|c| convert(src, c, items, quotes))
            .collect()
    };
    match raw.kind {
        RawKind::Paragraph => paragraph(src, raw.start, raw.end),
        RawKind::Heading(level) => heading(src, raw, level, quotes),
        RawKind::BlockQuote => Block {
            children: children(items, quotes + 1),
            ..leaf(span, BlockKind::BlockQuote)
        },
        RawKind::List(ordered) => Block {
            children: children(items, quotes),
            ..leaf(span, BlockKind::List { ordered })
        },
        RawKind::Item => item(src, raw, items, quotes),
        RawKind::FencedCode => fenced(src, raw),
        RawKind::IndentedCode => {
            let start = raw.lines.first().map_or(raw.start, |line| line.start);
            leaf(
                span,
                BlockKind::IndentedCode {
                    content: code_content(src, raw, start),
                },
            )
        }
        RawKind::Html => leaf(span, BlockKind::Html),
        RawKind::Rule => leaf(span, BlockKind::ThematicBreak),
    }
}

fn item(src: &str, raw: &Raw, items: usize, quotes: usize) -> Block {
    let marker_start = skip_spaces(src, raw.start);
    let bytes = src.as_bytes();
    let mut digits = marker_start;
    while digits < bytes.len() && bytes[digits].is_ascii_digit() {
        digits += 1;
    }
    let marker_end = (digits + 1).min(bytes.len());
    let task = raw
        .children
        .first()
        .filter(|c| c.kind == RawKind::Paragraph)
        .and_then(|p| checkbox(src, p.start));
    let children = raw
        .children
        .iter()
        .map(|child| convert(src, child, items + 1, quotes))
        .collect();
    Block {
        children,
        ..leaf(
            Span::new(raw.start, raw.end),
            BlockKind::ListItem(ListItem {
                depth: items,
                marker: Span::new(marker_start, marker_end),
                task,
            }),
        )
    }
}

fn leaf(span: Span, kind: BlockKind) -> Block {
    Block {
        span,
        kind,
        children: Vec::new(),
        inlines: Vec::new(),
    }
}

fn checkbox(src: &str, start: usize) -> Option<Task> {
    let state = match src.get(start..start + 3)? {
        "[ ]" => TaskState::Open,
        "[x]" | "[X]" => TaskState::Done,
        "[-]" => TaskState::Cancelled,
        _ => return None,
    };
    match src.as_bytes().get(start + 3) {
        None | Some(b' ' | b'\t' | b'\r' | b'\n') => Some(Task {
            state,
            checkbox: Span::new(start, start + 3),
        }),
        _ => None,
    }
}

fn segments(src: &str, start: usize, end: usize, quotes: usize) -> Vec<Span> {
    let bytes = src.as_bytes();
    lines(src, start, end)
        .enumerate()
        .map(|(i, (line, _))| {
            let stop = content_end(src, line).min(end);
            let mut j = line;
            if i > 0 {
                let mut remaining = quotes;
                loop {
                    j = skip_spaces(src, j);
                    if remaining > 0 && j < stop && bytes[j] == b'>' {
                        j += 1;
                        remaining -= 1;
                    } else {
                        break;
                    }
                }
            }
            Span::new(j.min(stop), stop)
        })
        .collect()
}

fn paragraph(src: &str, start: usize, end: usize) -> Block {
    let last = end.saturating_sub(1).max(start);
    leaf(
        Span::new(start, next_line_start(src, last).max(start)),
        BlockKind::Paragraph,
    )
}

fn heading(src: &str, raw: &Raw, level: u8, quotes: usize) -> Block {
    let span = Span::new(raw.start, raw.end);
    let last = raw.end.saturating_sub(1).max(raw.start);
    let underline = line_start(src, last);
    let bytes = src.as_bytes();
    let (start, mut end) = if underline > raw.start {
        (raw.start, content_end(src, underline - 1))
    } else {
        let mut j = skip_spaces(src, raw.start);
        while j < bytes.len() && bytes[j] == b'#' {
            j += 1;
        }
        let start = skip_spaces(src, j).min(content_end(src, raw.start));
        let mut end = content_end(src, raw.start);
        while end > start && matches!(bytes[end - 1], b' ' | b'\t') {
            end -= 1;
        }
        let mut hashes = end;
        while hashes > start && bytes[hashes - 1] == b'#' {
            hashes -= 1;
        }
        if hashes < end && (hashes == start || matches!(bytes[hashes - 1], b' ' | b'\t')) {
            end = hashes;
        }
        (start, end)
    };
    while end > start && matches!(bytes[end - 1], b' ' | b'\t') {
        end -= 1;
    }
    let lines = segments(src, start, end, quotes);
    leaf(
        span,
        BlockKind::Heading {
            level,
            content: Content {
                span: Span::new(start, end),
                lines,
            },
        },
    )
}

fn fenced(src: &str, raw: &Raw) -> Block {
    let bytes = src.as_bytes();
    let open = skip_spaces(src, raw.start);
    let fence = bytes.get(open).copied().unwrap_or(b'`');
    let mut j = open;
    while j < bytes.len() && bytes[j] == fence {
        j += 1;
    }
    let info_start = skip_spaces(src, j);
    let mut info_end = content_end(src, raw.start).max(info_start);
    while info_end > info_start && matches!(bytes[info_end - 1], b' ' | b'\t') {
        info_end -= 1;
    }
    let info = (info_end > info_start).then(|| Span::new(info_start, info_end));
    let content_start = next_line_start(src, raw.start).min(raw.end);
    let end = if content_end(src, raw.end) == raw.end && line_start(src, raw.end) < raw.end {
        next_line_start(src, raw.end)
    } else {
        raw.end
    };
    leaf(
        Span::new(raw.start, end),
        BlockKind::FencedCode {
            info,
            content: code_content(src, raw, content_start),
        },
    )
}

fn code_content(src: &str, raw: &Raw, start: usize) -> Content {
    let end = raw.code_end.unwrap_or(start).max(start);
    Content {
        span: Span::new(start, end),
        lines: raw.lines.iter().map(|&line| trim_eol(src, line)).collect(),
    }
}
