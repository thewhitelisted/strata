use std::fmt::Write;

use strata_parse::{Block, BlockKind, Content, Document, Inline, Span, TaskState};

fn s(text: &str, span: Span) -> String {
    format!(
        "{:?}",
        span.slice(text).expect("checked spans lie inside the text")
    )
}

fn c(text: &str, content: &Content) -> String {
    format!(
        "{:?}",
        content
            .text(text)
            .expect("checked content spans lie inside the text")
    )
}

fn inline(text: &str, inline: &Inline) -> String {
    match inline {
        Inline::Code { content, .. } => format!("code {}", c(text, content)),
        Inline::Math {
            content, display, ..
        } => format!(
            "{} {}",
            if *display { "dmath" } else { "math" },
            c(text, content)
        ),
        Inline::Link {
            image,
            label,
            target,
            angle,
            title,
            ..
        } => {
            let mut out = format!(
                "{} {} -> {}{}",
                if *image { "image" } else { "link" },
                s(text, *label),
                if *angle { "<>" } else { "" },
                s(text, *target)
            );
            if let Some(title) = title {
                write!(out, " title {}", s(text, *title))
                    .expect("writing to a String does not fail");
            }
            out
        }
        Inline::Autolink { target, .. } => format!("autolink {}", s(text, *target)),
        Inline::Html { span } => format!("html {}", s(text, *span)),
        Inline::Tag { normalized, .. } => format!("tag {normalized:?}"),
        Inline::TaskToken { name, arg, .. } => {
            format!("token {} {}", s(text, *name), s(text, *arg))
        }
        Inline::Priority { level, .. } => format!("prio {level:?}"),
    }
}

fn kind(text: &str, block: &Block) -> String {
    match &block.kind {
        BlockKind::Frontmatter(fm) => {
            format!("frontmatter tags={:?} aliases={:?}", fm.tags, fm.aliases)
        }
        BlockKind::Heading { level, content } => format!("h{level} {}", c(text, content)),
        BlockKind::Paragraph => "para".into(),
        BlockKind::BlockQuote => "quote".into(),
        BlockKind::List { ordered } => if *ordered { "olist" } else { "list" }.into(),
        BlockKind::ListItem(item) => {
            let mut out = format!("item d{} {}", item.depth, s(text, item.marker));
            if let Some(task) = item.task {
                let state = match task.state {
                    TaskState::Open => "open",
                    TaskState::Done => "done",
                    TaskState::Cancelled => "cancelled",
                };
                write!(out, " task={state} {}", s(text, task.checkbox))
                    .expect("writing to a String does not fail");
            }
            out
        }
        BlockKind::FencedCode { info, content } => format!(
            "fence info={} {}",
            info.map_or("-".into(), |i| s(text, i)),
            c(text, content)
        ),
        BlockKind::IndentedCode { content } => format!("indented {}", c(text, content)),
        BlockKind::DisplayMath { content, closed } => format!(
            "displaymath{} {}",
            if *closed { "" } else { " unterminated" },
            c(text, content)
        ),
        BlockKind::ThematicBreak => "rule".into(),
        BlockKind::Html => "html".into(),
        BlockKind::LinkDefinitions => "defs".into(),
        BlockKind::NestingLimit => "nesting-limit".into(),
        BlockKind::Unrendered => "unrendered".into(),
    }
}

fn block(text: &str, b: &Block, depth: usize, out: &mut String) {
    let pad = "  ".repeat(depth);
    writeln!(out, "{pad}{} {}", kind(text, b), s(text, b.span))
        .expect("writing to a String does not fail");
    for i in &b.inlines {
        writeln!(out, "{pad}  ~ {}", inline(text, i)).expect("writing to a String does not fail");
    }
    for c in &b.children {
        block(text, c, depth + 1, out);
    }
}

pub fn render(text: &str, doc: &Document) -> String {
    let mut out = String::new();
    for b in &doc.blocks() {
        block(text, b, 0, &mut out);
    }
    for d in &doc.diagnostics {
        writeln!(out, "! {} {}", s(text, d.span), d.message)
            .expect("writing to a String does not fail");
    }
    out
}

pub fn inline_spans(inline: &Inline) -> Vec<Span> {
    match inline {
        Inline::Code { span, content } | Inline::Math { span, content, .. } => {
            let mut v = vec![*span, content.span];
            v.extend(&content.lines);
            v
        }
        Inline::Link {
            span,
            label,
            target,
            title,
            ..
        } => {
            let mut v = vec![*span, *label, *target];
            v.extend(*title);
            v
        }
        Inline::Autolink { span, target } => vec![*span, *target],
        Inline::Html { span } | Inline::Priority { span, .. } => vec![*span],
        Inline::Tag { span, name, .. } => vec![*span, *name],
        Inline::TaskToken { span, name, arg } => vec![*span, *name, *arg],
    }
}

fn check_span(text: &str, span: Span, what: &str) -> Result<(), String> {
    if span.start > span.end || span.end > text.len() {
        return Err(format!(
            "{what} {span:?} out of bounds (len {})",
            text.len()
        ));
    }
    if !text.is_char_boundary(span.start) || !text.is_char_boundary(span.end) {
        return Err(format!("{what} {span:?} not on char boundaries"));
    }
    Ok(())
}

fn within(inner: Span, outer: Span) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

pub fn contents(block: &Block) -> Vec<&Content> {
    let mut v: Vec<&Content> = match &block.kind {
        BlockKind::Heading { content, .. }
        | BlockKind::DisplayMath { content, .. }
        | BlockKind::FencedCode { content, .. }
        | BlockKind::IndentedCode { content } => vec![content],
        _ => Vec::new(),
    };
    for i in &block.inlines {
        if let Inline::Code { content, .. } | Inline::Math { content, .. } = i {
            v.push(content);
        }
    }
    v
}

fn check_content(text: &str, content: &Content) -> Result<(), String> {
    let mut prev_end = content.span.start;
    for line in &content.lines {
        check_span(text, *line, "content line")?;
        if line.start < prev_end || !within(*line, content.span) {
            return Err(format!(
                "content line {line:?} out of order or outside {:?} in {:?}",
                content.span, content.lines
            ));
        }
        if line
            .slice(text)
            .expect("checked spans lie inside the text")
            .contains(['\n', '\r'])
        {
            return Err(format!("content line {line:?} holds a line ending"));
        }
        prev_end = line.end;
    }
    Ok(())
}

fn check_inlines(text: &str, block: &Block) -> Result<(), String> {
    for content in contents(block) {
        check_content(text, content)?;
    }
    let mut frames: Vec<(Span, usize)> = vec![(block.span, block.span.start)];
    for i in &block.inlines {
        while frames.len() > 1 && frames.last().is_some_and(|f| i.span().start >= f.0.end) {
            frames.pop();
        }
        let (scope, prev_end) = *frames.last().expect("the document frame is never popped");
        if !within(i.span(), scope) {
            return Err(format!(
                "inline {:?} straddles the link label {scope:?}",
                i.span()
            ));
        }
        for s in inline_spans(i) {
            check_span(text, s, "inline span")?;
            if !within(s, i.span()) || !within(s, block.span) {
                return Err(format!(
                    "inline part {s:?} escapes {:?} in {:?}",
                    i.span(),
                    block.span
                ));
            }
        }
        if i.span().start < prev_end {
            return Err(format!(
                "inline {:?} overlaps or precedes sibling ending {prev_end}",
                i.span()
            ));
        }
        if i.span().start == i.span().end {
            return Err(format!("empty inline {:?}", i.span()));
        }
        if let Some(top) = frames.last_mut() {
            top.1 = i.span().end;
        }
        if let Inline::Link { label, .. } = i {
            frames.push((*label, label.start));
        }
    }
    Ok(())
}

fn check_block(text: &str, block: &Block) -> Result<(), String> {
    if block.kind == BlockKind::Unrendered {
        return Err(format!("unrendered block {:?}", block.span));
    }
    for s in block_spans(block) {
        check_span(text, s, "block span")?;
        if !within(s, block.span) {
            return Err(format!("block part {s:?} escapes {:?}", block.span));
        }
    }
    check_inlines(text, block)?;
    let mut prev_end = block.span.start;
    for c in &block.children {
        if !within(c.span, block.span) {
            return Err(format!(
                "child {:?} escapes parent {:?}",
                c.span, block.span
            ));
        }
        if c.span.start < prev_end {
            return Err(format!(
                "child {:?} overlaps sibling ending {prev_end}",
                c.span
            ));
        }
        prev_end = c.span.end;
        check_block(text, c)?;
    }
    Ok(())
}

pub fn check_invariants(text: &str, doc: &Document) -> Result<(), String> {
    if doc.len != text.len() {
        return Err(format!("len {} != {}", doc.len, text.len()));
    }
    let mut pieces: Vec<(Span, bool)> = doc.blocks().iter().map(|b| (b.span, true)).collect();
    pieces.extend(doc.gaps().iter().map(|g| (*g, false)));
    pieces.sort_by_key(|(s, _)| (s.start, s.end));
    let mut pos = 0;
    for (span, is_block) in &pieces {
        if span.start != pos {
            return Err(format!("partition broken at {pos}: next piece {span:?}"));
        }
        if span.start >= span.end {
            return Err(format!("empty top-level piece {span:?}"));
        }
        check_span(text, *span, "top-level piece")?;
        let blank = span
            .slice(text)
            .expect("check_span passed for this piece")
            .chars()
            .all(|c| matches!(c, ' ' | '\t' | '\r' | '\n'));
        if !is_block && !blank {
            return Err(format!("gap {span:?} holds non-blank text"));
        }
        pos = span.end;
    }
    if pos != text.len() {
        return Err(format!("partition ends at {pos}, len {}", text.len()));
    }
    for b in &doc.blocks() {
        check_block(text, b)?;
    }
    for d in &doc.diagnostics {
        check_span(text, d.span, "diagnostic")?;
    }
    Ok(())
}

pub fn check_incremental(
    old: &str,
    start: usize,
    old_end: usize,
    insert: &str,
) -> Result<(), String> {
    let new = format!("{}{}{}", &old[..start], insert, &old[old_end..]);
    let previous = strata_parse::parse(old);
    let edit = strata_parse::Edit {
        start,
        old_end,
        new_end: start + insert.len(),
    };
    let incremental = strata_parse::reparse(&previous, &new, edit)
        .map_err(|e| e.to_string())?
        .document;
    let full = strata_parse::parse(&new);
    if incremental != full {
        return Err(format!(
            "incremental != full for {old:?} -> {new:?}\nincremental:\n{}\nfull:\n{}",
            render(&new, &incremental),
            render(&new, &full)
        ));
    }
    Ok(())
}

pub fn block_spans(block: &Block) -> Vec<Span> {
    let mut v = vec![block.span];
    match &block.kind {
        BlockKind::Frontmatter(fm) => v.push(fm.yaml),
        BlockKind::Heading { content, .. }
        | BlockKind::DisplayMath { content, .. }
        | BlockKind::IndentedCode { content } => {
            v.push(content.span);
            v.extend(&content.lines);
        }
        BlockKind::FencedCode { info, content } => {
            v.push(content.span);
            v.extend(&content.lines);
            v.extend(*info);
        }
        BlockKind::ListItem(item) => {
            v.push(item.marker);
            v.extend(item.task.map(|t| t.checkbox));
        }
        _ => {}
    }
    v
}
