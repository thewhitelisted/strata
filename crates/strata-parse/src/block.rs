use crate::defs::Defs;
use crate::scan::{
    Cursor, Html, MathOpen, atx, closing_fence, html_start, list_marker, math_closer, math_open,
    open_fence, setext, thematic_break,
};

pub const MAX_NESTING: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ListKind {
    Bullet(u8),
    Ordered(u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Container {
    Quote,
    List(ListKind),
    Item { width: usize, empty: bool },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Leaf {
    None,
    Paragraph(Defs),
    Fence {
        fence: u8,
        len: usize,
        indent: usize,
    },
    Math,
    Html(Html),
    Indented,
    Limit,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct State {
    pub(crate) containers: Vec<Container>,
    pub(crate) leaf: Leaf,
}

impl Default for State {
    fn default() -> Self {
        Self {
            containers: Vec::new(),
            leaf: Leaf::None,
        }
    }
}

impl State {
    pub(crate) fn is_empty(&self) -> bool {
        self.containers.is_empty() && self.leaf == Leaf::None
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Event {
    Close,
    Quote(usize),
    List(usize, bool),
    Item(usize, usize, usize),
    Para(usize, usize),
    ParaLine(usize, usize),
    Setext(u8),
    Atx(usize, u8, usize, usize),
    Rule(usize),
    Fence(usize, Option<(usize, usize)>),
    Code(usize, usize, bool),
    Blank,
    FenceEnd,
    Indented(usize, usize),
    Math(usize),
    MathLine(usize, usize),
    MathEnd(usize),
    Html(usize),
    HtmlEnd,
    Limit(usize),
}

#[cfg(test)]
pub(crate) fn step(state: &State, line: &str) -> (State, Vec<Event>) {
    let mut next = state.clone();
    let mut events = Vec::new();
    advance(&mut next, line, &mut events);
    (next, events)
}

struct Line<'a, 'b> {
    state: &'a mut State,
    out: &'b mut Vec<Event>,
    matched: usize,
    unmatched_open: bool,
}

impl Line<'_, '_> {
    fn close_unmatched(&mut self) {
        if !self.unmatched_open {
            return;
        }
        self.unmatched_open = false;
        if self.state.leaf != Leaf::None {
            self.state.leaf = Leaf::None;
            self.out.push(Event::Close);
        }
        for _ in self.matched..self.state.containers.len() {
            self.out.push(Event::Close);
        }
        self.state.containers.truncate(self.matched);
    }

    fn make_room(&mut self, item: Option<ListKind>) -> bool {
        self.close_unmatched();
        if let Some(Container::List(kind)) = self.state.containers.last()
            && Some(*kind) != item
        {
            self.state.containers.pop();
            self.out.push(Event::Close);
        }
        if let Some(Container::Item { empty, .. }) = self.state.containers.last_mut() {
            *empty = false;
        }
        self.state.containers.len() < MAX_NESTING
    }

    fn limit(&mut self, at: usize) {
        self.state.leaf = Leaf::Limit;
        self.out.push(Event::Limit(at));
    }
}

pub(crate) fn advance(state: &mut State, text: &str, out: &mut Vec<Event>) {
    let b = text.as_bytes();
    let mut c = Cursor::new(b);
    let mut matched = 0;
    for container in &state.containers {
        let ok = match *container {
            Container::Quote => {
                let (at, _) = c.nonspace();
                if c.indent() <= 3 && b.get(at) == Some(&b'>') {
                    c.skip_to_nonspace();
                    c.advance_bytes(1);
                    if matches!(c.peek(), Some(b' ' | b'\t')) {
                        c.advance_columns(1);
                    }
                    true
                } else {
                    false
                }
            }
            Container::List(_) => true,
            Container::Item { width, empty } => {
                if empty && c.blank() {
                    false
                } else if c.indent() >= width {
                    c.advance_columns(width);
                    true
                } else if c.blank() && !empty {
                    c.skip_to_nonspace();
                    true
                } else {
                    false
                }
            }
        };
        if !ok {
            break;
        }
        matched += 1;
    }
    let all = matched == state.containers.len();
    if all {
        match state.leaf {
            Leaf::Fence { fence, len, indent } => {
                let (at, _) = c.nonspace();
                if c.indent() <= 3 && closing_fence(b, at, fence) >= len {
                    state.leaf = Leaf::None;
                    out.push(Event::FenceEnd);
                    return;
                }
                let shallow_blank = c.blank() && c.indent() < 4;
                let mut strip = indent;
                while strip > 0 && matches!(c.peek(), Some(b' ' | b'\t')) {
                    c.advance_columns(1);
                    strip -= 1;
                }
                out.push(Event::Code(c.content_start(), b.len(), shallow_blank));
                return;
            }
            Leaf::Math => {
                let start = c.content_start();
                match math_closer(b, start) {
                    Some(close) => {
                        state.leaf = Leaf::None;
                        out.push(Event::MathLine(start, close));
                        out.push(Event::MathEnd(close));
                    }
                    None => out.push(Event::MathLine(start, b.len())),
                }
                return;
            }
            Leaf::Html(kind) => {
                if kind.ends_at_blank() && c.blank() {
                    state.leaf = Leaf::None;
                    out.push(Event::Close);
                } else {
                    if kind.ends_on(&b[c.pos()..]) {
                        state.leaf = Leaf::None;
                        out.push(Event::HtmlEnd);
                    }
                    return;
                }
            }
            Leaf::Indented => {
                if c.indent() >= 4 {
                    c.advance_columns(4);
                    out.push(Event::Code(c.content_start(), b.len(), false));
                    return;
                }
                if c.blank() {
                    out.push(Event::Blank);
                    return;
                }
                state.leaf = Leaf::None;
                out.push(Event::Close);
            }
            Leaf::Paragraph(_) => {
                if c.blank() {
                    state.leaf = Leaf::None;
                    out.push(Event::Close);
                }
            }
            Leaf::Limit => {
                if !c.blank() {
                    return;
                }
                state.leaf = Leaf::None;
                out.push(Event::Close);
            }
            Leaf::None => {}
        }
    }
    let lazy_candidate = !all && matches!(state.leaf, Leaf::Paragraph(_));
    let mut maybe_lazy = matches!(state.leaf, Leaf::Paragraph(_));
    let mut paragraph_tip = all && matches!(state.leaf, Leaf::Paragraph(_));
    let mut line = Line {
        state,
        out,
        matched,
        unmatched_open: true,
    };
    let mut opened = false;
    loop {
        let (at, _) = c.nonspace();
        let indent = c.indent();
        let blank = at == b.len();
        if indent >= 4 {
            if !maybe_lazy && !blank {
                if !line.make_room(None) {
                    line.limit(at);
                    return;
                }
                c.advance_columns(4);
                line.state.leaf = Leaf::Indented;
                line.out.push(Event::Indented(c.content_start(), b.len()));
                return;
            }
            break;
        }
        if b.get(at) == Some(&b'>') {
            if !line.make_room(None) {
                line.limit(at);
                return;
            }
            c.skip_to_nonspace();
            c.advance_bytes(1);
            if matches!(c.peek(), Some(b' ' | b'\t')) {
                c.advance_columns(1);
            }
            line.state.containers.push(Container::Quote);
            line.out.push(Event::Quote(at));
            opened = true;
            maybe_lazy = false;
            paragraph_tip = false;
            continue;
        }
        if let Some((level, start, end)) = atx(b, at) {
            if !line.make_room(None) {
                line.limit(at);
                return;
            }
            line.out.push(Event::Atx(at, level, start, end));
            return;
        }
        if let Some((fence, len, info)) = open_fence(b, at) {
            if !line.make_room(None) {
                line.limit(at);
                return;
            }
            line.state.leaf = Leaf::Fence { fence, len, indent };
            line.out.push(Event::Fence(at, info));
            return;
        }
        if let Some(math) = math_open(b, at) {
            if !line.make_room(None) {
                line.limit(at);
                return;
            }
            line.out.push(Event::Math(at));
            match math {
                MathOpen::Closed(close) => {
                    line.out.push(Event::MathLine(at + 2, close));
                    line.out.push(Event::MathEnd(close));
                }
                MathOpen::Open => {
                    line.state.leaf = Leaf::Math;
                    line.out.push(Event::MathLine(at + 2, b.len()));
                }
            }
            return;
        }
        if let Some(kind) = html_start(b, at, !maybe_lazy) {
            if !line.make_room(None) {
                line.limit(at);
                return;
            }
            line.out.push(Event::Html(at));
            if kind.ends_on(&b[at..]) {
                line.out.push(Event::HtmlEnd);
            } else {
                line.state.leaf = Leaf::Html(kind);
            }
            return;
        }
        if paragraph_tip
            && let (Some(level), Leaf::Paragraph(defs)) = (setext(b, at), line.state.leaf)
            && defs.has_text()
        {
            line.state.leaf = Leaf::None;
            line.out.push(Event::Setext(level));
            return;
        }
        if thematic_break(b, at) {
            if !line.make_room(None) {
                line.limit(at);
                return;
            }
            line.out.push(Event::Rule(at));
            return;
        }
        if let Some(marker) = list_marker(&c, paragraph_tip) {
            if !line.make_room(Some(marker.kind)) {
                line.limit(at);
                return;
            }
            if line.state.containers.last() != Some(&Container::List(marker.kind)) {
                line.state.containers.push(Container::List(marker.kind));
                line.out.push(Event::List(c.pos(), marker.ordered()));
                if line.state.containers.len() >= MAX_NESTING {
                    line.limit(at);
                    return;
                }
            }
            line.state.containers.push(Container::Item {
                width: marker.width,
                empty: true,
            });
            line.out.push(Event::Item(c.pos(), at, at + marker.len));
            c = marker.cursor;
            opened = true;
            maybe_lazy = false;
            paragraph_tip = false;
            continue;
        }
        break;
    }
    let (at, _) = c.nonspace();
    let blank = at == b.len();
    if !opened && lazy_candidate && !blank {
        if let Leaf::Paragraph(defs) = line.state.leaf {
            line.state.leaf = Leaf::Paragraph(defs.feed(&b[at..]));
        }
        line.out.push(Event::ParaLine(at, b.len()));
        return;
    }
    if paragraph_tip && !blank {
        if let Leaf::Paragraph(defs) = line.state.leaf {
            line.state.leaf = Leaf::Paragraph(defs.feed(&b[at..]));
        }
        line.out.push(Event::ParaLine(at, b.len()));
        return;
    }
    line.close_unmatched();
    if blank {
        return;
    }
    if !line.make_room(None) {
        line.limit(at);
        return;
    }
    line.state.leaf = Leaf::Paragraph(Defs::Start.feed(&b[at..]));
    line.out.push(Event::Para(at, b.len()));
}

#[cfg(test)]
pub(crate) fn describe(state: &State) -> String {
    use std::fmt::Write as _;
    let mut out = String::new();
    for c in &state.containers {
        match *c {
            Container::Quote => out.push_str("q."),
            Container::List(ListKind::Bullet(b)) => {
                write!(out, "lb{b}.").expect("writing to a String");
            }
            Container::List(ListKind::Ordered(d)) => {
                write!(out, "lo{d}.").expect("writing to a String");
            }
            Container::Item { width, empty } => {
                write!(out, "i{width}{}.", if empty { "e" } else { "f" })
                    .expect("writing to a String");
            }
        }
    }
    let leaf = match state.leaf {
        Leaf::None => "n".to_owned(),
        Leaf::Paragraph(_) => "p".to_owned(),
        Leaf::Fence { fence, len, indent } => format!("f{fence},{len},{indent}"),
        Leaf::Math => "m".to_owned(),
        Leaf::Html(Html::Comment) => "hc".to_owned(),
        Leaf::Html(Html::Block) => "hb".to_owned(),
        Leaf::Html(other) => format!("h{other:?}"),
        Leaf::Indented => "c".to_owned(),
        Leaf::Limit => "x".to_owned(),
    };
    out.push_str(&leaf);
    out
}

#[cfg(test)]
mod tests {
    use super::{MAX_NESTING, State, describe, step};

    fn after(lines: &[&str]) -> State {
        lines
            .iter()
            .fold(State::default(), |state, line| step(&state, line).0)
    }

    const TRANSITIONS: &[(&[&str], &str, &str)] = &[
        (&[], "", "n"),
        (&[], "a", "p"),
        (&[], "> a", "q.p"),
        (&[], ">", "q.n"),
        (&[], "# h", "n"),
        (&[], "```", "f96,3,0"),
        (&[], "  ~~~~ x", "f126,4,2"),
        (&[], "$$", "m"),
        (&[], "$$ x", "m"),
        (&[], "$$x$$", "n"),
        (&[], "$$$$", "n"),
        (&[], "$$$", "p"),
        (&[], "$$ a $$ b", "p"),
        (&[], "\\$$", "p"),
        (&[], "<div>", "hb"),
        (&[], "<!--", "hc"),
        (&[], "<!-- a -->", "n"),
        (&[], "<a href=\"x\">", "hTag"),
        (&[], "<pre>", "hRaw"),
        (&[], "<pre></style>", "n"),
        (&[], "<?", "hInstruction"),
        (&[], "<!X", "hDeclaration"),
        (&[], "<![CDATA[", "hCdata"),
        (&[], "---", "n"),
        (&[], "===", "p"),
        (&[], "- a", "lb45.i2f.p"),
        (&[], "-", "lb45.i2e.n"),
        (&[], "-     a", "lb45.i2f.c"),
        (&[], "1. a", "lo46.i3f.p"),
        (&[], "    a", "c"),
        (&[], "\ta", "c"),
        (&["a"], "", "n"),
        (&["a"], "b", "p"),
        (&["a"], "===", "n"),
        (&["a"], "---", "n"),
        (&["a"], "    b", "p"),
        (&["a"], "```", "f96,3,0"),
        (&["a"], "$$", "m"),
        (&["a"], "<div>", "hb"),
        (&["a"], "<a href=\"x\">", "p"),
        (&["a"], "# h", "n"),
        (&["a"], "- b", "lb45.i2f.p"),
        (&["a"], "-", "n"),
        (&["a"], "*", "p"),
        (&["a"], "2. b", "p"),
        (&["a"], "1. b", "lo46.i3f.p"),
        (&["a"], "> b", "q.p"),
        (&["[a]: /u"], "===", "p"),
        (&["[a]: /u"], "---", "n"),
        (&["[a]:"], "===", "n"),
        (&["```"], "```", "n"),
        (&["```"], "````", "n"),
        (&["````"], "```", "f96,4,0"),
        (&["```"], "~~~", "f96,3,0"),
        (&["```"], "    ```", "f96,3,0"),
        (&["```"], "x", "f96,3,0"),
        (&["```"], "", "f96,3,0"),
        (&["$$"], "$$", "n"),
        (&["$$"], "x $$", "n"),
        (&["$$"], "$$ x", "m"),
        (&["$$"], "", "m"),
        (&["$$"], "- a", "m"),
        (&["$$"], "\\$$", "m"),
        (&["$$"], "x$$$", "m"),
        (&["$$"], "$$$$", "m"),
        (&["$$"], "    $$", "n"),
        (&["<!--"], "-->", "n"),
        (&["<!--"], "", "hc"),
        (&["<div>"], "", "n"),
        (&["<div>"], "x", "hb"),
        (&["    a"], "    b", "c"),
        (&["    a"], "", "c"),
        (&["    a"], "b", "p"),
        (&["> a"], "> b", "q.p"),
        (&["> a"], "b", "q.p"),
        (&["> a"], "", "n"),
        (&["> a"], "> ", "q.n"),
        (&["> ```"], "x", "p"),
        (&["> $$"], "x", "p"),
        (&["> $$"], "> x", "q.m"),
        (&["- a"], "  b", "lb45.i2f.p"),
        (&["- a"], "b", "lb45.i2f.p"),
        (&["- a"], "", "lb45.i2f.n"),
        (&["- a", ""], "  c", "lb45.i2f.p"),
        (&["- a", ""], "c", "p"),
        (&["- a"], "- c", "lb45.i2f.p"),
        (&["- a"], "* c", "lb42.i2f.p"),
        (&["-"], "", "lb45.n"),
        (&["-"], "    ", "lb45.n"),
        (&["- a"], "    ", "lb45.i2f.n"),
        (&["-"], "  a", "lb45.i2f.p"),
        (&["- $$"], "x", "p"),
        (&["- $$"], "  x", "lb45.i2f.m"),
    ];

    #[test]
    fn each_state_and_line_class_moves_to_the_tabled_state() {
        for &(setup, line, expected) in TRANSITIONS {
            let before = after(setup);
            let (next, _) = step(&before, line);
            assert_eq!(describe(&next), expected, "{setup:?} then {line:?}");
        }
    }

    #[test]
    fn opening_past_the_nesting_cap_becomes_a_limit_leaf() {
        let deep = ">".repeat(MAX_NESTING + 3);
        let state = after(&[&deep]);
        assert_eq!(state.containers.len(), MAX_NESTING);
        assert_eq!(describe(&state).rsplit('.').next(), Some("x"));
        let (next, _) = step(&state, &">".repeat(MAX_NESTING));
        assert_eq!(next.containers.len(), MAX_NESTING);
        let (closed, _) = step(&state, "");
        assert!(closed.is_empty());
    }

    #[test]
    fn step_is_deterministic_and_does_not_change_its_input() {
        let state = after(&["> - a", ">   ```"]);
        let copy = state.clone();
        assert_eq!(step(&state, "> x"), step(&copy, "> x"));
        assert_eq!(state, copy);
    }
}
