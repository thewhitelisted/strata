use crate::block::ListKind;

#[derive(Clone, Copy, Debug)]
pub(crate) struct Cursor<'a> {
    b: &'a [u8],
    pos: usize,
    col: usize,
    partial: bool,
}

impl<'a> Cursor<'a> {
    pub(crate) fn new(b: &'a [u8]) -> Self {
        Self {
            b,
            pos: 0,
            col: 0,
            partial: false,
        }
    }

    pub(crate) fn pos(&self) -> usize {
        self.pos
    }

    pub(crate) fn peek(&self) -> Option<u8> {
        self.b.get(self.pos).copied()
    }

    pub(crate) fn nonspace(&self) -> (usize, usize) {
        let (mut pos, mut col) = (self.pos, self.col);
        while let Some(&ch) = self.b.get(pos) {
            match ch {
                b' ' => col += 1,
                b'\t' => col += 4 - col % 4,
                _ => break,
            }
            pos += 1;
        }
        (pos, col)
    }

    pub(crate) fn indent(&self) -> usize {
        self.nonspace().1 - self.col
    }

    pub(crate) fn blank(&self) -> bool {
        self.nonspace().0 == self.b.len()
    }

    pub(crate) fn skip_to_nonspace(&mut self) {
        let (pos, col) = self.nonspace();
        self.pos = pos;
        self.col = col;
        self.partial = false;
    }

    pub(crate) fn advance_columns(&mut self, mut n: usize) {
        while n > 0 {
            match self.peek() {
                Some(b'\t') => {
                    let width = 4 - self.col % 4;
                    if width > n {
                        self.col += n;
                        self.partial = true;
                        n = 0;
                    } else {
                        self.col += width;
                        self.pos += 1;
                        self.partial = false;
                        n -= width;
                    }
                }
                Some(_) => {
                    self.col += 1;
                    self.pos += 1;
                    self.partial = false;
                    n -= 1;
                }
                None => n = 0,
            }
        }
    }

    pub(crate) fn advance_bytes(&mut self, n: usize) {
        self.pos += n;
        self.col += n;
        self.partial = false;
    }

    pub(crate) fn content_start(&self) -> usize {
        self.pos + usize::from(self.partial)
    }
}

fn is_space(b: u8) -> bool {
    b == b' ' || b == b'\t'
}

pub(crate) fn rest_blank(b: &[u8], from: usize) -> bool {
    b.get(from..)
        .is_none_or(|rest| rest.iter().all(|&c| is_space(c)))
}

fn run(b: &[u8], at: usize, ch: u8) -> usize {
    b.get(at..)
        .map_or(0, |rest| rest.iter().take_while(|&&c| c == ch).count())
}

fn skip_spaces(b: &[u8], mut i: usize) -> usize {
    while b.get(i).is_some_and(|&c| is_space(c)) {
        i += 1;
    }
    i
}

pub(crate) fn atx(b: &[u8], at: usize) -> Option<(u8, usize, usize)> {
    let hashes = run(b, at, b'#');
    if !(1..=6).contains(&hashes) || b.get(at + hashes).is_some_and(|&c| !is_space(c)) {
        return None;
    }
    let start = skip_spaces(b, at + hashes);
    let mut end = b.len();
    while end > start && is_space(b[end - 1]) {
        end -= 1;
    }
    let mut closing = end;
    while closing > start && b[closing - 1] == b'#' {
        closing -= 1;
    }
    if closing < end && (closing == start || is_space(b[closing - 1])) {
        end = closing;
    }
    while end > start && is_space(b[end - 1]) {
        end -= 1;
    }
    let level = u8::try_from(hashes).ok()?;
    Some((level, start, end))
}

pub(crate) type InfoRange = Option<(usize, usize)>;

pub(crate) fn open_fence(b: &[u8], at: usize) -> Option<(u8, usize, InfoRange)> {
    let fence = *b.get(at)?;
    if fence != b'`' && fence != b'~' {
        return None;
    }
    let len = run(b, at, fence);
    if len < 3 {
        return None;
    }
    let start = skip_spaces(b, at + len);
    if fence == b'`' && b[start..].contains(&b'`') {
        return None;
    }
    let mut end = b.len();
    while end > start && is_space(b[end - 1]) {
        end -= 1;
    }
    Some((fence, len, (end > start).then_some((start, end))))
}

pub(crate) fn closing_fence(b: &[u8], at: usize, fence: u8) -> usize {
    let len = run(b, at, fence);
    if len >= 3 && rest_blank(b, at + len) {
        len
    } else {
        0
    }
}

pub(crate) fn setext(b: &[u8], at: usize) -> Option<u8> {
    let level = match b.get(at)? {
        b'=' => 1,
        b'-' => 2,
        _ => return None,
    };
    rest_blank(b, at + run(b, at, b[at])).then_some(level)
}

pub(crate) fn thematic_break(b: &[u8], at: usize) -> bool {
    let Some(&mark) = b.get(at) else {
        return false;
    };
    if !matches!(mark, b'*' | b'-' | b'_') {
        return false;
    }
    let mut count = 0;
    for &c in &b[at..] {
        if c == mark {
            count += 1;
        } else if !is_space(c) {
            return false;
        }
    }
    count >= 3
}

pub(crate) enum MathOpen {
    Open,
    Closed(usize),
}

fn exact_pair(b: &[u8], i: usize) -> bool {
    run(b, i, b'$') == 2 && (i == 0 || b[i - 1] != b'$')
}

pub(crate) fn math_open(b: &[u8], at: usize) -> Option<MathOpen> {
    if run(b, at, b'$') == 4 && rest_blank(b, at + 4) {
        return Some(MathOpen::Closed(at + 2));
    }
    if !exact_pair(b, at) {
        return None;
    }
    let mut i = at + 2;
    while i < b.len() {
        match b[i] {
            b'\\' => i += 2,
            b'$' => {
                if exact_pair(b, i) {
                    return rest_blank(b, i + 2).then_some(MathOpen::Closed(i));
                }
                i += run(b, i, b'$');
            }
            _ => i += 1,
        }
    }
    Some(MathOpen::Open)
}

pub(crate) fn math_closer(b: &[u8], from: usize) -> Option<usize> {
    let mut i = from;
    while i < b.len() {
        match b[i] {
            b'\\' => i += 2,
            b'$' => {
                let n = run(b, i, b'$');
                if n == 2 && (i == 0 || b[i - 1] != b'$') && rest_blank(b, i + 2) {
                    return Some(i);
                }
                i += n;
            }
            _ => i += 1,
        }
    }
    None
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Html {
    Raw,
    Comment,
    Instruction,
    Declaration,
    Cdata,
    Block,
    Tag,
}

const RAW_TAGS: [&[u8]; 4] = [b"pre", b"script", b"style", b"textarea"];

const BLOCK_TAGS: [&[u8]; 62] = [
    b"address",
    b"article",
    b"aside",
    b"base",
    b"basefont",
    b"blockquote",
    b"body",
    b"caption",
    b"center",
    b"col",
    b"colgroup",
    b"dd",
    b"details",
    b"dialog",
    b"dir",
    b"div",
    b"dl",
    b"dt",
    b"fieldset",
    b"figcaption",
    b"figure",
    b"footer",
    b"form",
    b"frame",
    b"frameset",
    b"h1",
    b"h2",
    b"h3",
    b"h4",
    b"h5",
    b"h6",
    b"head",
    b"header",
    b"hr",
    b"html",
    b"iframe",
    b"legend",
    b"li",
    b"link",
    b"main",
    b"menu",
    b"menuitem",
    b"nav",
    b"noframes",
    b"ol",
    b"optgroup",
    b"option",
    b"p",
    b"param",
    b"search",
    b"section",
    b"summary",
    b"table",
    b"tbody",
    b"td",
    b"tfoot",
    b"th",
    b"thead",
    b"title",
    b"tr",
    b"track",
    b"ul",
];

fn contains_ci(hay: &[u8], needle: &[u8]) -> bool {
    hay.windows(needle.len())
        .any(|w| w.eq_ignore_ascii_case(needle))
}

impl Html {
    pub(crate) fn ends_at_blank(self) -> bool {
        matches!(self, Self::Block | Self::Tag)
    }

    pub(crate) fn ends_on(self, line: &[u8]) -> bool {
        match self {
            Self::Raw => [&b"</pre>"[..], b"</script>", b"</style>", b"</textarea>"]
                .iter()
                .any(|end| contains_ci(line, end)),
            Self::Comment => contains_ci(line, b"-->"),
            Self::Instruction => contains_ci(line, b"?>"),
            Self::Declaration => line.contains(&b'>'),
            Self::Cdata => contains_ci(line, b"]]>"),
            Self::Block | Self::Tag => false,
        }
    }
}

fn tag_name(b: &[u8], at: usize) -> usize {
    let mut i = at;
    if !b.get(i).is_some_and(u8::is_ascii_alphabetic) {
        return at;
    }
    while b
        .get(i)
        .is_some_and(|&c| c.is_ascii_alphanumeric() || c == b'-')
    {
        i += 1;
    }
    i
}

pub(crate) fn html_start(b: &[u8], at: usize, allow_tag: bool) -> Option<Html> {
    if b.get(at) != Some(&b'<') {
        return None;
    }
    let rest = &b[at + 1..];
    if rest.starts_with(b"!--") {
        return Some(Html::Comment);
    }
    if rest.starts_with(b"?") {
        return Some(Html::Instruction);
    }
    if rest.starts_with(b"![CDATA[") {
        return Some(Html::Cdata);
    }
    if rest.first() == Some(&b'!') && rest.get(1).is_some_and(u8::is_ascii_alphabetic) {
        return Some(Html::Declaration);
    }
    let closing = rest.first() == Some(&b'/');
    let name_start = at + 1 + usize::from(closing);
    let name_end = tag_name(b, name_start);
    let name = &b[name_start..name_end];
    let after = b.get(name_end).copied();
    if !closing
        && RAW_TAGS.iter().any(|t| t.eq_ignore_ascii_case(name))
        && after.is_none_or(|c| is_space(c) || c == b'>')
    {
        return Some(Html::Raw);
    }
    if BLOCK_TAGS.iter().any(|t| t.eq_ignore_ascii_case(name))
        && (after.is_none_or(|c| is_space(c) || c == b'>')
            || (after == Some(b'/') && b.get(name_end + 1) == Some(&b'>')))
    {
        return Some(Html::Block);
    }
    if allow_tag && name_end > name_start {
        let end = if closing {
            closing_tag_end(b, name_end)
        } else {
            open_tag_end(b, name_end)
        };
        if end.is_some_and(|e| rest_blank(b, e)) {
            return Some(Html::Tag);
        }
    }
    None
}

fn closing_tag_end(b: &[u8], i: usize) -> Option<usize> {
    let i = skip_spaces(b, i);
    (b.get(i) == Some(&b'>')).then_some(i + 1)
}

fn open_tag_end(b: &[u8], mut i: usize) -> Option<usize> {
    loop {
        let spaced = skip_spaces(b, i);
        match b.get(spaced) {
            Some(b'>') => return Some(spaced + 1),
            Some(b'/') => return (b.get(spaced + 1) == Some(&b'>')).then_some(spaced + 2),
            Some(&c) if spaced > i && (c.is_ascii_alphabetic() || c == b'_' || c == b':') => {
                i = spaced + 1;
                while b.get(i).is_some_and(|&c| {
                    c.is_ascii_alphanumeric() || matches!(c, b'_' | b'.' | b':' | b'-')
                }) {
                    i += 1;
                }
                let eq = skip_spaces(b, i);
                if b.get(eq) == Some(&b'=') {
                    let v = skip_spaces(b, eq + 1);
                    i = attribute_value_end(b, v)?;
                }
            }
            _ => return None,
        }
    }
}

fn attribute_value_end(b: &[u8], at: usize) -> Option<usize> {
    match b.get(at)? {
        &q @ (b'"' | b'\'') => {
            let close = b[at + 1..].iter().position(|&c| c == q)?;
            Some(at + 1 + close + 1)
        }
        _ => {
            let len = b[at..]
                .iter()
                .take_while(|&&c| {
                    !matches!(c, b' ' | b'\t' | b'"' | b'\'' | b'=' | b'<' | b'>' | b'`')
                })
                .count();
            (len > 0).then_some(at + len)
        }
    }
}

pub(crate) struct Marker<'a> {
    pub(crate) kind: ListKind,
    pub(crate) len: usize,
    pub(crate) width: usize,
    pub(crate) cursor: Cursor<'a>,
}

impl Marker<'_> {
    pub(crate) fn ordered(&self) -> bool {
        matches!(self.kind, ListKind::Ordered(_))
    }
}

pub(crate) fn list_marker<'a>(c: &Cursor<'a>, interrupts: bool) -> Option<Marker<'a>> {
    let b = c.b;
    let (at, _) = c.nonspace();
    let indent = c.indent();
    if indent >= 4 {
        return None;
    }
    let (kind, len) = match *b.get(at)? {
        mark @ (b'-' | b'+' | b'*') => (ListKind::Bullet(mark), 1),
        d if d.is_ascii_digit() => {
            let digits = b[at..].iter().take_while(|c| c.is_ascii_digit()).count();
            if digits > 9 {
                return None;
            }
            let delim = *b.get(at + digits)?;
            if delim != b'.' && delim != b')' {
                return None;
            }
            let one =
                b[at + digits - 1] == b'1' && b[at..at + digits - 1].iter().all(|&d| d == b'0');
            if interrupts && !one {
                return None;
            }
            (ListKind::Ordered(delim), digits + 1)
        }
        _ => return None,
    };
    if b.get(at + len).is_some_and(|&ch| !is_space(ch)) {
        return None;
    }
    if interrupts && rest_blank(b, at + len) {
        return None;
    }
    let mut cursor = *c;
    cursor.skip_to_nonspace();
    cursor.advance_bytes(len);
    let saved = cursor;
    let start_col = cursor.col;
    while cursor.col - start_col <= 5 && matches!(cursor.peek(), Some(b' ' | b'\t')) {
        cursor.advance_columns(1);
    }
    let spaces = cursor.col - start_col;
    let padding = if !(1..5).contains(&spaces) || cursor.peek().is_none() {
        let spaced = spaces > 0;
        cursor = saved;
        if spaced {
            cursor.advance_columns(1);
        }
        len + 1
    } else {
        len + spaces
    };
    Some(Marker {
        kind,
        len,
        width: indent + padding,
        cursor,
    })
}
