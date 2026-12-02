mod block;
mod build;
#[cfg(test)]
mod chained;
#[cfg(test)]
mod conformance;
mod defs;
#[cfg(test)]
mod differential;
#[cfg(test)]
mod exhaustive;
mod frontmatter;
mod inline;
#[cfg(test)]
mod lean_diff;
mod lines;
mod model;
#[cfg(test)]
mod oracle;
#[cfg(test)]
mod perf;
mod scan;
mod seq;

use std::fmt;

pub use block::MAX_NESTING;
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

fn tops(run: build::Run) -> Vec<(Block, bool)> {
    run.blocks
        .into_iter()
        .map(|t| (t.block, t.resume))
        .collect()
}

fn located_frontmatter(
    text: &str,
    located: Option<(Span, Span)>,
) -> (Vec<(Block, bool)>, Vec<Diagnostic>, usize) {
    match located {
        Some((span, yaml)) => {
            let (block, diagnostic) = frontmatter::block(text, span, yaml);
            (
                vec![(block, false)],
                diagnostic.into_iter().collect(),
                span.end,
            )
        }
        None => (Vec::new(), Vec::new(), 0),
    }
}

pub fn parse(text: &str) -> Document {
    let (mut blocks, diagnostics, body_start) =
        located_frontmatter(text, frontmatter::locate(text));
    blocks.extend(tops(build::run(text, body_start, |_| false)));
    Document {
        len: text.len(),
        blocks: Blocks::from_blocks(blocks),
        diagnostics,
    }
}

fn resume_index(old: &Blocks, body: usize, before: usize) -> usize {
    let mut i = old.starting_at_or_before(before.saturating_sub(1));
    while i > body {
        let candidate = i - 1;
        if old.get(candidate).is_some_and(|b| b.resume) {
            return candidate;
        }
        i -= 1;
    }
    body
}

struct Plan {
    kept: Blocks,
    #[cfg(test)]
    keep: Option<usize>,
    fresh: Vec<(Block, bool)>,
    resume: Option<(usize, usize)>,
    diagnostics: Vec<Diagnostic>,
    region: Span,
}

fn plan(previous: &Document, text: &str, edit: Edit) -> Result<Plan, EditMismatch> {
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
        let keep = resume_index(old, body, edit.start);
        let restart = match old.get(keep) {
            Some(b) if keep > body => b.start,
            _ => body_start,
        };
        (old.prefix(keep), previous.diagnostics.clone(), restart)
    } else {
        let (blocks, diagnostics, body_start) = located_frontmatter(text, located);
        (Blocks::default().append(blocks), diagnostics, body_start)
    };
    let mut resume = None;
    let run = build::run(text, restart, |p| {
        if !frontmatter_unchanged || p < edit.new_end {
            return false;
        }
        let at = p - edit.new_end + edit.old_end;
        let found = old
            .starting_at_or_before(at)
            .checked_sub(1)
            .filter(|&i| i >= body && old.get(i).is_some_and(|b| b.start == at && b.resume));
        resume = found.map(|i| (i, p));
        found.is_some()
    });
    let first = if frontmatter_unchanged { restart } else { 0 };
    let fresh = tops(run);
    let region = match resume {
        Some(_) => Span::new(first, fresh.last().map_or(first, |(b, _)| b.span.end)),
        None => Span::new(first, text.len()),
    };
    Ok(Plan {
        #[cfg(test)]
        keep: frontmatter_unchanged.then(|| kept.len()),
        kept,
        fresh,
        resume,
        diagnostics,
        region,
    })
}

pub fn reparse(previous: &Document, text: &str, edit: Edit) -> Result<Reparsed, EditMismatch> {
    let plan = plan(previous, text, edit)?;
    let blocks = match plan.resume {
        Some((i, at)) => plan
            .kept
            .append(plan.fresh)
            .append_moved(previous.blocks.suffix(i), at),
        None => plan.kept.append(plan.fresh),
    };
    Ok(Reparsed {
        document: Document {
            len: text.len(),
            blocks,
            diagnostics: plan.diagnostics,
        },
        region: plan.region,
    })
}

#[cfg(test)]
pub(crate) struct SpliceParts {
    pub(crate) keep: usize,
    pub(crate) fresh: Vec<Span>,
    pub(crate) resume: Option<usize>,
}

#[cfg(test)]
pub(crate) fn splice_parts(previous: &Document, text: &str, edit: Edit) -> Option<SpliceParts> {
    let plan = plan(previous, text, edit).ok()?;
    Some(SpliceParts {
        keep: plan.keep?,
        fresh: plan.fresh.iter().map(|(b, _)| b.span).collect(),
        resume: plan.resume.map(|(i, _)| i),
    })
}
