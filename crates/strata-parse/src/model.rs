use std::fmt;

use crate::seq::Blocks;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub const fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }

    pub fn slice(self, text: &str) -> Option<&str> {
        text.get(self.start..self.end)
    }

    pub(crate) fn shifted(self, delta: isize) -> Self {
        Self {
            start: self.start.wrapping_add_signed(delta),
            end: self.end.wrapping_add_signed(delta),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Content {
    pub span: Span,
    pub lines: Vec<Span>,
}

impl Content {
    pub fn text(&self, text: &str) -> Option<String> {
        let mut out = String::with_capacity(self.span.end.saturating_sub(self.span.start));
        for (i, line) in self.lines.iter().enumerate() {
            if i > 0 {
                out.push('\n');
            }
            out.push_str(line.slice(text)?);
        }
        Some(out)
    }

    pub(crate) fn shift(&mut self, delta: isize) {
        self.span = self.span.shifted(delta);
        for line in &mut self.lines {
            *line = line.shifted(delta);
        }
    }
}

#[derive(Clone)]
pub struct Document {
    pub len: usize,
    pub(crate) blocks: Blocks,
    pub diagnostics: Vec<Diagnostic>,
}

impl Document {
    pub fn blocks(&self) -> Vec<Block> {
        self.blocks.iter().map(|b| b.absolute()).collect()
    }

    pub fn block_count(&self) -> usize {
        self.blocks.len()
    }

    pub fn block(&self, index: usize) -> Option<Block> {
        self.blocks.get(index).map(|b| b.absolute())
    }

    pub fn block_index_at(&self, pos: usize) -> Option<usize> {
        self.blocks
            .starting_at_or_before(pos)
            .checked_sub(1)
            .filter(|&i| self.blocks.get(i).is_some_and(|b| pos < b.end()))
    }

    pub fn gaps(&self) -> Vec<Span> {
        let mut gaps = Vec::new();
        let mut pos = 0;
        for block in self.blocks.iter() {
            if block.start > pos {
                gaps.push(Span::new(pos, block.start));
            }
            pos = block.end();
        }
        if self.len > pos {
            gaps.push(Span::new(pos, self.len));
        }
        gaps
    }
}

impl PartialEq for Document {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len
            && self.diagnostics == other.diagnostics
            && self.blocks.len() == other.blocks.len()
            && self
                .blocks
                .iter()
                .zip(other.blocks.iter())
                .all(|(a, b)| a.start == b.start && a.block == b.block)
    }
}

impl Eq for Document {}

impl fmt::Debug for Document {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Document")
            .field("len", &self.len)
            .field("blocks", &self.blocks())
            .field("diagnostics", &self.diagnostics)
            .finish()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub span: Span,
    pub message: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub span: Span,
    pub kind: BlockKind,
    pub children: Vec<Block>,
    pub inlines: Vec<Inline>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BlockKind {
    Frontmatter(Frontmatter),
    Heading {
        level: u8,
        content: Content,
    },
    Paragraph,
    BlockQuote,
    List {
        ordered: bool,
    },
    ListItem(ListItem),
    FencedCode {
        info: Option<Span>,
        content: Content,
    },
    IndentedCode {
        content: Content,
    },
    DisplayMath {
        content: Content,
        closed: bool,
    },
    ThematicBreak,
    Html,
    LinkDefinitions,
    NestingLimit,
    Unrendered,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frontmatter {
    pub yaml: Span,
    pub tags: Vec<String>,
    pub aliases: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ListItem {
    pub depth: usize,
    pub marker: Span,
    pub task: Option<Task>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Task {
    pub state: TaskState,
    pub checkbox: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TaskState {
    Open,
    Done,
    Cancelled,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Priority {
    High,
    Med,
    Low,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Inline {
    Code {
        span: Span,
        content: Content,
    },
    Math {
        span: Span,
        content: Content,
        display: bool,
    },
    Link {
        span: Span,
        image: bool,
        label: Span,
        target: Span,
        angle: bool,
        title: Option<Span>,
    },
    Autolink {
        span: Span,
        target: Span,
    },
    Html {
        span: Span,
    },
    Tag {
        span: Span,
        name: Span,
        normalized: String,
    },
    TaskToken {
        span: Span,
        name: Span,
        arg: Span,
    },
    Priority {
        span: Span,
        level: Priority,
    },
}

impl Inline {
    pub fn span(&self) -> Span {
        match self {
            Self::Code { span, .. }
            | Self::Math { span, .. }
            | Self::Link { span, .. }
            | Self::Autolink { span, .. }
            | Self::Html { span }
            | Self::Tag { span, .. }
            | Self::TaskToken { span, .. }
            | Self::Priority { span, .. } => *span,
        }
    }

    fn shift(&mut self, delta: isize) {
        match self {
            Self::Code { span, content } | Self::Math { span, content, .. } => {
                *span = span.shifted(delta);
                content.shift(delta);
            }
            Self::Link {
                span,
                label,
                target,
                title,
                ..
            } => {
                *span = span.shifted(delta);
                *label = label.shifted(delta);
                *target = target.shifted(delta);
                if let Some(title) = title {
                    *title = title.shifted(delta);
                }
            }
            Self::Autolink { span, target } => {
                *span = span.shifted(delta);
                *target = target.shifted(delta);
            }
            Self::Html { span } | Self::Priority { span, .. } => *span = span.shifted(delta),
            Self::Tag { span, name, .. } => {
                *span = span.shifted(delta);
                *name = name.shifted(delta);
            }
            Self::TaskToken { span, name, arg } => {
                *span = span.shifted(delta);
                *name = name.shifted(delta);
                *arg = arg.shifted(delta);
            }
        }
    }
}

impl Block {
    pub(crate) fn shift(&mut self, delta: isize) {
        self.span = self.span.shifted(delta);
        match &mut self.kind {
            BlockKind::Frontmatter(fm) => fm.yaml = fm.yaml.shifted(delta),
            BlockKind::Heading { content, .. }
            | BlockKind::DisplayMath { content, .. }
            | BlockKind::IndentedCode { content } => {
                content.shift(delta);
            }
            BlockKind::FencedCode { info, content } => {
                content.shift(delta);
                if let Some(info) = info {
                    *info = info.shifted(delta);
                }
            }
            BlockKind::ListItem(item) => {
                item.marker = item.marker.shifted(delta);
                if let Some(task) = &mut item.task {
                    task.checkbox = task.checkbox.shifted(delta);
                }
            }
            BlockKind::Paragraph
            | BlockKind::BlockQuote
            | BlockKind::List { .. }
            | BlockKind::ThematicBreak
            | BlockKind::Html
            | BlockKind::LinkDefinitions
            | BlockKind::NestingLimit
            | BlockKind::Unrendered => {}
        }
        for child in &mut self.children {
            child.shift(delta);
        }
        for inline in &mut self.inlines {
            inline.shift(delta);
        }
    }
}
