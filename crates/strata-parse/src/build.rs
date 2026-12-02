use crate::block::{Event, State, advance};
use crate::defs::definition_lines;
use crate::inline;
use crate::lines::{content_end, line_start, next_line_start};
use crate::model::{Block, BlockKind, Content, ListItem, Span, Task, TaskState};

#[cfg(test)]
thread_local! {
    static LINES_STEPPED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn lines_stepped() -> usize {
    LINES_STEPPED.with(std::cell::Cell::get)
}

pub(crate) struct Top {
    pub(crate) block: Block,
    pub(crate) resume: bool,
}

struct Line {
    text: Span,
    end: usize,
}

enum Kind {
    Quote,
    List(bool),
    Item(Span, Option<Task>),
    Paragraph(Vec<Line>),
    Fence {
        info: Option<Span>,
        content: usize,
        lines: Vec<Span>,
        last: Option<usize>,
    },
    Indented {
        lines: Vec<Span>,
        blanks: Vec<Span>,
        last: usize,
    },
    Math {
        lines: Vec<Span>,
        close: Option<usize>,
    },
    Html,
    Limit,
}

struct Node {
    kind: Kind,
    start: usize,
    end: usize,
    children: Vec<Block>,
    resume: bool,
}

struct Builder<'a> {
    src: &'a str,
    stack: Vec<Node>,
    out: Vec<Top>,
    line: usize,
    text_end: usize,
    end: usize,
    resume: bool,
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

fn trim_end(src: &str, span: Span) -> Span {
    let b = src.as_bytes();
    let mut end = span.end;
    while end > span.start && matches!(b[end - 1], b' ' | b'\t') {
        end -= 1;
    }
    Span::new(span.start, end)
}

impl Builder<'_> {
    fn node(&mut self, kind: Kind, start: usize) {
        let resume = self.stack.is_empty() && self.resume;
        self.stack.push(Node {
            kind,
            start,
            end: self.end,
            children: Vec::new(),
            resume,
        });
    }

    fn attach(&mut self, block: Block, resume: bool) {
        match self.stack.last_mut() {
            Some(parent) => parent.children.push(block),
            None => {
                let mut block = block;
                block.span.start = line_start(self.src, block.span.start);
                self.out.push(Top { block, resume });
            }
        }
    }

    fn emit(&mut self, block: Block) {
        let resume = self.stack.is_empty() && self.resume;
        self.attach(block, resume);
    }

    fn top(&mut self) -> Option<&mut Node> {
        self.stack.last_mut()
    }

    fn apply(&mut self, event: Event) {
        let at = |p: usize| self.line + p;
        match event {
            Event::Close => self.close(),
            Event::Quote(p) => self.node(Kind::Quote, at(p)),
            Event::List(p, ordered) => self.node(Kind::List(ordered), at(p)),
            Event::Item(p, m, q) => self.node(Kind::Item(Span::new(at(m), at(q)), None), at(p)),
            Event::Para(p, q) => {
                let line = Line {
                    text: Span::new(at(p), at(q)),
                    end: self.end,
                };
                self.node(Kind::Paragraph(vec![line]), at(p));
            }
            Event::ParaLine(p, q) => {
                let (text, end) = (Span::new(at(p), at(q)), self.end);
                if let Some(Node {
                    kind: Kind::Paragraph(lines),
                    ..
                }) = self.top()
                {
                    lines.push(Line { text, end });
                }
            }
            Event::Setext(level) => {
                if let Some(node) = self.stack.pop() {
                    self.paragraph(node, Some(level));
                }
            }
            Event::Atx(p, level, s, e) => {
                let content = Span::new(at(s), at(e).max(at(s)));
                let block = Block {
                    inlines: inline::scan(self.src, &[content], false),
                    ..leaf(
                        Span::new(at(p), self.end),
                        BlockKind::Heading {
                            level,
                            content: Content {
                                span: content,
                                lines: if content.start < content.end {
                                    vec![content]
                                } else {
                                    Vec::new()
                                },
                            },
                        },
                    )
                };
                self.emit(block);
            }
            Event::Rule(p) => self.emit(leaf(Span::new(at(p), self.end), BlockKind::ThematicBreak)),
            Event::Fence(p, info) => {
                let info = info.map(|(s, e)| Span::new(at(s), at(e)));
                let content = self.end;
                self.node(
                    Kind::Fence {
                        info,
                        content,
                        lines: Vec::new(),
                        last: None,
                    },
                    at(p),
                );
            }
            Event::Code(p, q, shallow_blank) => {
                let span = self.code_line(Span::new(at(p), at(q).max(at(p))));
                let end = self.end;
                let bytes = &self.src.as_bytes()[span.start..span.end];
                let blank = bytes.iter().all(|&c| c == b' ' || c == b'\t');
                let dropped = shallow_blank && end == self.text_end;
                match self.top() {
                    Some(Node {
                        kind: Kind::Fence { lines, last, .. },
                        ..
                    }) => {
                        if !dropped {
                            lines.push(span);
                            *last = Some(end);
                        }
                    }
                    Some(Node {
                        kind:
                            Kind::Indented {
                                lines,
                                blanks,
                                last,
                            },
                        ..
                    }) => {
                        if blank {
                            blanks.push(span);
                        } else {
                            lines.append(blanks);
                            lines.push(span);
                            *last = end;
                        }
                    }
                    _ => {}
                }
            }
            Event::Blank => {
                let span = self.code_line(Span::new(self.text_end, self.text_end));
                if let Some(Node {
                    kind: Kind::Indented { blanks, .. },
                    ..
                }) = self.top()
                {
                    blanks.push(span);
                }
            }
            Event::FenceEnd | Event::HtmlEnd => self.close_line(),
            Event::Indented(p, q) => {
                let span = Span::new(at(p), at(q).max(at(p)));
                let last = self.end;
                self.node(
                    Kind::Indented {
                        lines: vec![span],
                        blanks: Vec::new(),
                        last,
                    },
                    at(p),
                );
            }
            Event::Math(p) => self.node(
                Kind::Math {
                    lines: Vec::new(),
                    close: None,
                },
                at(p),
            ),
            Event::MathLine(p, q) => {
                let span = Span::new(at(p), at(q).max(at(p)));
                if let Some(Node {
                    kind: Kind::Math { lines, .. },
                    ..
                }) = self.top()
                {
                    lines.push(span);
                }
            }
            Event::MathEnd(p) => {
                let close = at(p);
                if let Some(Node {
                    kind: Kind::Math { close: c, .. },
                    ..
                }) = self.top()
                {
                    *c = Some(close);
                }
                self.close_line();
            }
            Event::Html(p) => self.node(Kind::Html, at(p)),
            Event::Limit(p) => self.node(Kind::Limit, at(p)),
        }
    }

    fn code_line(&self, span: Span) -> Span {
        if span.start == span.end && span.end == self.text_end && self.end == self.text_end + 2 {
            Span::new(span.end + 1, span.end + 1)
        } else {
            span
        }
    }

    fn close_line(&mut self) {
        let end = self.end;
        if let Some(node) = self.top() {
            node.end = end;
        }
        self.close();
    }

    fn close(&mut self) {
        let Some(mut node) = self.stack.pop() else {
            return;
        };
        let span = Span::new(node.start, node.end);
        let children = std::mem::take(&mut node.children);
        let block = match node.kind {
            Kind::Paragraph(_) => return self.paragraph(node, None),
            Kind::Quote => Block {
                children,
                ..leaf(span, BlockKind::BlockQuote)
            },
            Kind::List(ordered) => {
                let end = children.last().map_or(span.end, |c| c.span.end);
                Block {
                    children,
                    ..leaf(Span::new(span.start, end), BlockKind::List { ordered })
                }
            }
            Kind::Item(marker, task) => {
                let depth = self
                    .stack
                    .iter()
                    .filter(|n| matches!(n.kind, Kind::Item(..)))
                    .count();
                Block {
                    children,
                    ..leaf(
                        span,
                        BlockKind::ListItem(ListItem {
                            depth,
                            marker,
                            task,
                        }),
                    )
                }
            }
            Kind::Fence {
                info,
                content,
                lines,
                last,
            } => leaf(
                span,
                BlockKind::FencedCode {
                    info,
                    content: Content {
                        span: Span::new(content, last.unwrap_or(content).max(content)),
                        lines,
                    },
                },
            ),
            Kind::Indented { lines, last, .. } => {
                let start = lines.first().map_or(span.start, |l| l.start);
                leaf(
                    Span::new(span.start, last),
                    BlockKind::IndentedCode {
                        content: Content {
                            span: Span::new(start, last),
                            lines,
                        },
                    },
                )
            }
            Kind::Math { lines, close } => {
                let start = lines.first().map_or(span.start, |l| l.start);
                let end = close.unwrap_or_else(|| lines.last().map_or(start, |l| l.end));
                leaf(
                    span,
                    BlockKind::DisplayMath {
                        content: Content {
                            span: Span::new(start, end.max(start)),
                            lines,
                        },
                        closed: close.is_some(),
                    },
                )
            }
            Kind::Html => leaf(span, BlockKind::Html),
            Kind::Limit => leaf(span, BlockKind::NestingLimit),
        };
        self.attach(block, node.resume);
    }

    fn paragraph(&mut self, node: Node, setext: Option<u8>) {
        let Kind::Paragraph(lines) = node.kind else {
            return;
        };
        let src = self.src;
        let defs = definition_lines(
            lines
                .iter()
                .map(|l| &src.as_bytes()[l.text.start..l.text.end]),
        );
        let mut resume = node.resume;
        if defs > 0 {
            if self.stack.is_empty() {
                let span = Span::new(node.start, lines[defs - 1].end);
                self.attach(leaf(span, BlockKind::LinkDefinitions), resume);
            }
            resume = false;
        }
        let Some(first) = lines.get(defs) else {
            return;
        };
        let start = first.text.start;
        let rest = &lines[defs..];
        let end = match setext {
            Some(_) => self.end,
            None => rest.last().map_or(node.end, |l| l.end),
        };
        let span = Span::new(start, end);
        let block = match setext {
            Some(level) => {
                let mut segments: Vec<Span> = rest.iter().map(|l| l.text).collect();
                if let Some(last) = segments.last_mut() {
                    *last = trim_end(src, *last);
                }
                let content = Span::new(start, segments.last().map_or(start, |l| l.end));
                Block {
                    inlines: inline::scan(src, &segments, false),
                    ..leaf(
                        span,
                        BlockKind::Heading {
                            level,
                            content: Content {
                                span: content,
                                lines: segments,
                            },
                        },
                    )
                }
            }
            None => {
                let mut segments: Vec<Span> = rest.iter().map(|l| l.text).collect();
                let task = match self.stack.last_mut() {
                    Some(Node {
                        kind: Kind::Item(_, task),
                        children,
                        ..
                    }) if children.is_empty() => {
                        *task = checkbox(src, start);
                        *task
                    }
                    _ => None,
                };
                if let (Some(task), Some(first)) = (task, segments.first_mut()) {
                    first.start = task.checkbox.end.min(first.end);
                }
                Block {
                    inlines: inline::scan(src, &segments, task.is_some()),
                    ..leaf(span, BlockKind::Paragraph)
                }
            }
        };
        self.attach(block, resume);
    }

    fn end_line(&mut self) {
        let end = self.end;
        for node in &mut self.stack {
            node.end = end;
        }
    }
}

pub(crate) struct Run {
    pub(crate) blocks: Vec<Top>,
}

pub(crate) fn run(src: &str, from: usize, mut stop: impl FnMut(usize) -> bool) -> Run {
    let mut builder = Builder {
        src,
        stack: Vec::new(),
        out: Vec::new(),
        line: from,
        text_end: from,
        end: from,
        resume: true,
    };
    let mut state = State::default();
    let mut events = Vec::new();
    let mut pos = from;
    while pos < src.len() {
        if state.is_empty() && stop(pos) {
            return Run {
                blocks: builder.out,
            };
        }
        #[cfg(test)]
        LINES_STEPPED.with(|c| c.set(c.get() + 1));
        let text_end = content_end(src, pos);
        let end = next_line_start(src, pos);
        builder.line = pos;
        builder.text_end = text_end;
        builder.end = end;
        builder.resume = state.is_empty();
        events.clear();
        advance(&mut state, &src[pos..text_end], &mut events);
        for &event in &events {
            builder.apply(event);
        }
        builder.end_line();
        pos = end;
    }
    while !builder.stack.is_empty() {
        builder.close();
    }
    Run {
        blocks: builder.out,
    }
}
