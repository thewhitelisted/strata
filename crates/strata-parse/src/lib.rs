mod block;

pub use block::MAX_NESTING;
mod frontmatter;
mod inline;
#[cfg(test)]
mod lean_diff;
mod lines;
mod model;
mod seq;

use std::fmt;

use lines::next_line_start;
use seq::Blocks;

pub use model::{
    Block, BlockKind, Content, Diagnostic, Document, Frontmatter, Inline, ListItem, Priority, Span,
    Task, TaskState,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Edit {
    pub start: usize,
    pub old_end: usize,
    pub new_end: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EditMismatch {
    pub edit: Edit,
    pub previous_len: usize,
    pub new_len: usize,
}

impl fmt::Display for EditMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "edit {:?} does not turn a {}-byte document into a {}-byte one",
            self.edit, self.previous_len, self.new_len
        )
    }
}

impl std::error::Error for EditMismatch {}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reparsed {
    pub document: Document,
    pub region: Span,
}

pub fn parse(text: &str) -> Document {
    let mut blocks = Vec::new();
    let mut diagnostics = Vec::new();
    let body_start = match frontmatter::locate(text) {
        Some((span, yaml)) => {
            let (block, diagnostic) = frontmatter::block(text, span, yaml);
            blocks.push(block);
            diagnostics.extend(diagnostic);
            span.end
        }
        None => 0,
    };
    blocks.extend(block::BlockParser::new(text, body_start));
    document(text.len(), blocks, diagnostics)
}

pub fn reparse(previous: &Document, text: &str, edit: Edit) -> Result<Reparsed, EditMismatch> {
    let consistent = edit.start <= edit.old_end
        && edit.old_end <= previous.len
        && edit.start <= edit.new_end
        && previous.len - edit.old_end + edit.new_end == text.len();
    if !consistent {
        return Err(EditMismatch {
            edit,
            previous_len: previous.len,
            new_len: text.len(),
        });
    }
    let delta = edit.new_end as isize - edit.old_end as isize;
    let old = &previous.blocks;
    let old_frontmatter = old
        .get(0)
        .filter(|first| matches!(first.block.kind, BlockKind::Frontmatter(_)))
        .map(|first| first.absolute());
    let body = usize::from(old_frontmatter.is_some());
    let first_line_end = next_line_start(text, 0);
    let located = if old_frontmatter.is_none() && edit.start >= first_line_end {
        frontmatter::locate_within(text, edit.start, next_line_start(text, edit.new_end))
    } else {
        frontmatter::locate(text)
    };
    let frontmatter_unchanged = match (&old_frontmatter, located) {
        (None, None) => true,
        (Some(old), Some((span, _))) => old.span == span && edit.start >= span.end,
        _ => false,
    };

    let (kept, diagnostics, restart) = if frontmatter_unchanged {
        let body_start = old_frontmatter.as_ref().map_or(0, |fm| fm.span.end);
        let (restart, keep) = restart_point(old, body, body_start, edit.start);
        (old.prefix(keep), previous.diagnostics.clone(), restart)
    } else {
        let mut diagnostics = Vec::new();
        let mut blocks = Vec::new();
        let body_start = match located {
            Some((span, yaml)) => {
                let (block, diagnostic) = frontmatter::block(text, span, yaml);
                blocks.push(block);
                diagnostics.extend(diagnostic);
                span.end
            }
            None => 0,
        };
        (Blocks::default().append(blocks), diagnostics, body_start)
    };
    let first = if frontmatter_unchanged { restart } else { 0 };
    let mut region = Span::new(first, restart);
    let mut fresh: Vec<Block> = Vec::new();
    let mut last_fresh = kept.len().checked_sub(1).and_then(|i| ending(&kept, i));
    for block in block::BlockParser::new(text, restart) {
        if block.span.start >= edit.new_end && !follows_definitions(last_fresh, block.span.start) {
            let old_start = block.span.start.wrapping_add_signed(-delta);
            let candidate = old.starting_at_or_before(old_start).checked_sub(1);
            let resume = candidate.filter(|&r| {
                r >= body
                    && old.get(r).is_some_and(|b| b.start == old_start)
                    && !follows_definitions(
                        r.checked_sub(1).and_then(|p| ending(old, p)),
                        old_start,
                    )
            });
            if let Some(resume) = resume {
                let blocks = kept
                    .append(fresh)
                    .append_moved(old.suffix(resume), block.span.start);
                return Ok(Reparsed {
                    document: Document {
                        len: text.len(),
                        blocks,
                        diagnostics,
                    },
                    region,
                });
            }
        }
        region.end = block.span.end;
        last_fresh = Some((block.kind == BlockKind::LinkDefinitions, block.span.end));
        fresh.push(block);
    }
    Ok(Reparsed {
        document: Document {
            len: text.len(),
            blocks: kept.append(fresh),
            diagnostics,
        },
        region: Span::new(region.start, text.len()),
    })
}

fn ending(blocks: &Blocks, i: usize) -> Option<(bool, usize)> {
    blocks
        .get(i)
        .map(|b| (b.block.kind == BlockKind::LinkDefinitions, b.end()))
}

pub(crate) fn restart_point(
    old: &Blocks,
    body: usize,
    body_start: usize,
    at: usize,
) -> (usize, usize) {
    let containing = old.starting_at_or_before(at).saturating_sub(body);
    let mut keep = containing.saturating_sub(2);
    while keep > 0
        && follows_definitions(
            ending(old, body + keep - 1),
            old.get(body + keep).map_or(body_start, |b| b.start),
        )
    {
        keep -= 1;
    }
    let restart = if containing >= 2 {
        old.get(body + keep).map_or(body_start, |b| b.start)
    } else {
        body_start
    };
    (restart, body + keep)
}

fn follows_definitions(previous: Option<(bool, usize)>, start: usize) -> bool {
    previous.is_some_and(|(definitions, end)| definitions && end == start)
}

fn document(len: usize, blocks: Vec<Block>, diagnostics: Vec<Diagnostic>) -> Document {
    Document {
        len,
        blocks: Blocks::from_blocks(blocks),
        diagnostics,
    }
}

#[cfg(test)]
mod splice_tests {
    use crate::{Edit, block, parse, reparse, seq};

    fn fed_for_one_space_edit(unit: &str, count: usize) -> (usize, usize) {
        let text = unit.repeat(count);
        let at = text.len() / 2 / unit.len() * unit.len() + unit.find('\n').unwrap_or(0);
        let new = format!("{} {}", &text[..at], &text[at..]);
        let edit = Edit {
            start: at,
            old_end: at,
            new_end: at + 1,
        };
        let doc = parse(&text);
        let before = block::bytes_fed();
        let re = reparse(&doc, &new, edit).expect("the edit matches both texts");
        let fed = block::bytes_fed() - before;
        assert_eq!(re.document.len, new.len());
        (fed, text.len())
    }

    #[test]
    fn a_one_space_reparse_feeds_a_bounded_number_of_bytes_whatever_the_note_length() {
        let bound = 6 * block::INITIAL_WINDOW;
        for unit in ["$$\n", "a\n\n", "$$\nx = 1\n$$\n", "$$\n===\n", "> $$\nx\n"] {
            let mut previous = None;
            for bytes in [64 << 10, 192 << 10] {
                let count = bytes / unit.len();
                let (fed, n) = fed_for_one_space_edit(unit, count);
                assert!(
                    fed <= bound,
                    "{unit:?} x{count} ({n} bytes): fed {fed}, bound {bound}"
                );
                if let Some(smaller) = previous {
                    assert!(
                        fed <= smaller + block::INITIAL_WINDOW,
                        "{unit:?}: {smaller} then {fed}"
                    );
                }
                previous = Some(fed);
            }
        }
    }

    fn nodes_for_one_space_edit(unit: &str, count: usize) -> (usize, usize) {
        let text = unit.repeat(count);
        let at = text.len() / 2 / unit.len() * unit.len() + unit.find('\n').unwrap_or(0);
        let new = format!("{} {}", &text[..at], &text[at..]);
        let edit = Edit {
            start: at,
            old_end: at,
            new_end: at + 1,
        };
        let doc = parse(&text);
        let before = seq::nodes_built();
        let re = reparse(&doc, &new, edit).expect("the edit matches both texts");
        let built = seq::nodes_built() - before;
        assert_eq!(re.document, parse(&new), "{unit:?} x{count}");
        (built, re.region.end - re.region.start)
    }

    #[test]
    fn reparse_builds_logarithmically_many_nodes_outside_the_rebuilt_region() {
        for unit in ["a\n\n", "$$\n", "- a\n\n# h\n"] {
            let mut previous = None;
            for count in [1 << 10, 1 << 13, 1 << 16] {
                let (built, rebuilt) = nodes_for_one_space_edit(unit, count);
                let log = count.ilog2() as usize + 1;
                assert!(rebuilt < 64, "{unit:?} x{count}: rebuilt {rebuilt} bytes");
                assert!(
                    built <= 12 * log,
                    "{unit:?} x{count}: built {built} tree nodes, bound {}",
                    12 * log
                );
                if let Some(smaller) = previous {
                    assert!(
                        built <= smaller + 12 * 3,
                        "{unit:?}: {smaller} nodes at an 8x smaller input, {built} now"
                    );
                }
                previous = Some(built);
            }
        }
    }
}
