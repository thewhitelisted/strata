const MAX_LABEL: u16 = 999;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Defs {
    Text,
    Start,
    Label { chars: u16, nonblank: bool },
    Colon { newline: bool },
    Dest,
    Title { close: u8, own_line: bool },
}

fn is_space(b: u8) -> bool {
    b == b' ' || b == b'\t'
}

fn skip_spaces(b: &[u8], mut i: usize) -> usize {
    while b.get(i).is_some_and(|&c| is_space(c)) {
        i += 1;
    }
    i
}

fn escapes(b: &[u8], i: usize) -> bool {
    b[i] == b'\\' && b.get(i + 1).is_some_and(u8::is_ascii_punctuation)
}

fn destination_end(b: &[u8], at: usize) -> Option<usize> {
    if b[at] == b'<' {
        let mut i = at + 1;
        while i < b.len() {
            match b[i] {
                b'>' => return Some(i + 1),
                b'<' => return None,
                _ if escapes(b, i) => i += 2,
                _ => i += 1,
            }
        }
        return None;
    }
    let mut depth = 0usize;
    let mut i = at;
    while i < b.len() {
        match b[i] {
            c if c <= b' ' || c == 0x7f => break,
            _ if escapes(b, i) => {
                i += 2;
                continue;
            }
            b'(' => {
                depth += 1;
                if depth > 32 {
                    return None;
                }
            }
            b')' => {
                if depth == 0 {
                    break;
                }
                depth -= 1;
            }
            _ => {}
        }
        i += 1;
    }
    (i > at && depth == 0).then_some(i)
}

impl Defs {
    pub(crate) fn has_text(self) -> bool {
        !matches!(self, Self::Start | Self::Dest)
    }

    pub(crate) fn feed(self, b: &[u8]) -> Self {
        let mut state = self;
        let mut i = skip_spaces(b, 0);
        loop {
            match state {
                Self::Text => return Self::Text,
                Self::Start => {
                    if b.get(i) != Some(&b'[') {
                        return Self::Text;
                    }
                    i += 1;
                    state = Self::Label {
                        chars: 0,
                        nonblank: false,
                    };
                }
                Self::Label {
                    mut chars,
                    mut nonblank,
                } => {
                    loop {
                        if chars > MAX_LABEL {
                            return Self::Text;
                        }
                        let Some(&c) = b.get(i) else {
                            return Self::Label {
                                chars: chars + 1,
                                nonblank,
                            };
                        };
                        if escapes(b, i) {
                            chars += 2;
                            nonblank = true;
                            i += 2;
                            continue;
                        }
                        match c {
                            b'[' => return Self::Text,
                            b']' => break,
                            _ => {
                                if c & 0xc0 != 0x80 {
                                    chars += 1;
                                }
                                nonblank |= !is_space(c);
                                i += 1;
                            }
                        }
                    }
                    if !nonblank || b.get(i + 1) != Some(&b':') {
                        return Self::Text;
                    }
                    i += 2;
                    state = Self::Colon { newline: false };
                }
                Self::Colon { newline } => {
                    i = skip_spaces(b, i);
                    if i == b.len() {
                        return if newline {
                            Self::Text
                        } else {
                            Self::Colon { newline: true }
                        };
                    }
                    let Some(end) = destination_end(b, i) else {
                        return Self::Text;
                    };
                    let after = skip_spaces(b, end);
                    if after == b.len() {
                        return Self::Dest;
                    }
                    if after == end {
                        return Self::Text;
                    }
                    let Some(close) = title_close(b[after]) else {
                        return Self::Text;
                    };
                    i = after + 1;
                    state = Self::Title {
                        close,
                        own_line: false,
                    };
                }
                Self::Dest => match b.get(i).copied().and_then(title_close) {
                    Some(close) => {
                        i += 1;
                        state = Self::Title {
                            close,
                            own_line: true,
                        };
                    }
                    None => state = Self::Start,
                },
                Self::Title { close, .. } => {
                    while i < b.len() {
                        if escapes(b, i) {
                            i += 2;
                            continue;
                        }
                        if b[i] == close {
                            return if skip_spaces(b, i + 1) == b.len() {
                                Self::Start
                            } else {
                                Self::Text
                            };
                        }
                        if close == b')' && b[i] == b'(' {
                            return Self::Text;
                        }
                        i += 1;
                    }
                    return state;
                }
            }
        }
    }
}

#[cfg(test)]
impl Defs {
    pub(crate) fn describe(self) -> String {
        match self {
            Self::Text => "t".to_owned(),
            Self::Start => "s".to_owned(),
            Self::Label { chars, nonblank } => {
                format!("l{chars}{}", if nonblank { "e" } else { "f" })
            }
            Self::Colon { newline } => format!("c{}", u8::from(newline)),
            Self::Dest => "d".to_owned(),
            Self::Title { close, own_line } => format!("T{close}{}", u8::from(own_line)),
        }
    }
}

fn title_close(open: u8) -> Option<u8> {
    match open {
        b'"' => Some(b'"'),
        b'\'' => Some(b'\''),
        b'(' => Some(b')'),
        _ => None,
    }
}

pub(crate) fn definition_lines<'a>(lines: impl IntoIterator<Item = &'a [u8]>) -> usize {
    let mut state = Defs::Start;
    let mut committed = 0;
    let mut without_title = None;
    let mut count = 0;
    for (k, line) in lines.into_iter().enumerate() {
        count = k + 1;
        if state == Defs::Dest {
            let first = line.get(skip_spaces(line, 0)).copied();
            if first.and_then(title_close).is_none() {
                committed = k;
                without_title = None;
            }
        }
        if matches!(state, Defs::Start | Defs::Text) {
            without_title = None;
        }
        let next = state.feed(line);
        match next {
            Defs::Start => {
                committed = k + 1;
                without_title = None;
            }
            Defs::Dest => without_title = Some(k + 1),
            Defs::Text => {
                return without_title.map_or(committed, |w| committed.max(w));
            }
            Defs::Label { .. } | Defs::Colon { .. } | Defs::Title { .. } => {}
        }
        state = next;
    }
    match state {
        Defs::Start | Defs::Dest => count,
        Defs::Title { own_line: true, .. } => without_title.map_or(committed, |w| committed.max(w)),
        _ => committed,
    }
}
