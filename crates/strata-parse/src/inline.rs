#[cfg(test)]
use std::cell::Cell;
use std::cmp::Reverse;
use std::collections::HashMap;

use unicode_normalization::UnicodeNormalization;
use unicode_properties::{GeneralCategory, GeneralCategoryGroup, UnicodeGeneralCategory};

use crate::lines::next_line_start;
use crate::model::{Content, Inline, Priority, Span};

#[derive(Clone, Copy)]
struct C {
    pos: usize,
    ch: char,
    len: usize,
}

struct Opener {
    bracket: usize,
    image: bool,
}

struct Parens {
    next_special: Vec<usize>,
    closing: Vec<Option<usize>>,
}

struct Scanner {
    chars: Vec<C>,
    end: usize,
    tokens: bool,
    out: Vec<Inline>,
    openers: Vec<Opener>,
    inactive_below: usize,
    parens: Option<Parens>,
    display_fails_from: Option<usize>,
    #[cfg(test)]
    steps: Cell<usize>,
    occurrences: HashMap<&'static str, Vec<usize>>,
    code_runs: Option<HashMap<usize, Vec<usize>>>,
    math_fails_from: Option<usize>,
    token_fails_before: usize,
}

pub(crate) fn scan(text: &str, segments: &[Span], tokens: bool) -> Vec<Inline> {
    scanned(text, segments, tokens).out
}

#[cfg(test)]
fn scan_counted(text: &str, segments: &[Span], tokens: bool) -> (Vec<Inline>, usize) {
    let scanner = scanned(text, segments, tokens);
    (scanner.out, scanner.steps.get())
}

fn scanned(text: &str, segments: &[Span], tokens: bool) -> Scanner {
    let mut chars = Vec::new();
    for (i, seg) in segments.iter().enumerate() {
        if i > 0 {
            let prev = segments[i - 1].end;
            chars.push(C {
                pos: prev,
                ch: '\n',
                len: next_line_start(text, prev) - prev,
            });
        }
        chars.extend(text[seg.start..seg.end].char_indices().map(|(off, ch)| C {
            pos: seg.start + off,
            ch,
            len: ch.len_utf8(),
        }));
    }
    let end = segments.last().map_or(0, |s| s.end);
    let mut scanner = Scanner {
        chars,
        end,
        tokens,
        out: Vec::new(),
        openers: Vec::new(),
        inactive_below: 0,
        parens: None,
        display_fails_from: None,
        #[cfg(test)]
        steps: Cell::new(0),
        occurrences: HashMap::new(),
        code_runs: None,
        math_fails_from: None,
        token_fails_before: 0,
    };
    scanner.run();
    scanner
        .out
        .sort_by_key(|inline| (inline.span().start, Reverse(inline.span().end)));
    scanner
}

pub(crate) fn is_tag_char(ch: char) -> bool {
    matches!(ch, '_' | '-' | '/')
        || matches!(
            ch.general_category_group(),
            GeneralCategoryGroup::Letter | GeneralCategoryGroup::Mark
        )
        || ch.general_category() == GeneralCategory::DecimalNumber
}

fn is_letter(ch: char) -> bool {
    ch.general_category_group() == GeneralCategoryGroup::Letter
}

pub(crate) fn normalize_tag(name: &str) -> String {
    name.nfc().collect()
}

impl Scanner {
    fn step(&self) {
        #[cfg(test)]
        self.steps.set(self.steps.get() + 1);
    }

    fn ch(&self, i: usize) -> Option<char> {
        self.step();
        self.chars.get(i).map(|c| c.ch)
    }

    fn is(&self, i: usize, ch: char) -> bool {
        self.ch(i) == Some(ch)
    }

    fn starts_with(&self, i: usize, seq: &str) -> bool {
        seq.chars().enumerate().all(|(k, p)| self.is(i + k, p))
    }

    fn pos(&self, i: usize) -> usize {
        self.chars.get(i).map_or(self.end, |c| c.pos)
    }

    fn span(&self, a: usize, b: usize) -> Span {
        let start = self.pos(a);
        match b.checked_sub(1).and_then(|last| self.chars.get(last)) {
            Some(last) if b > a => Span::new(start, last.pos + last.len),
            _ => Span::new(start, start),
        }
    }

    fn content(&self, a: usize, b: usize) -> Content {
        let mut lines = Vec::new();
        let mut start = self.pos(a);
        for k in a..b {
            if self.chars[k].ch == '\n' {
                lines.push(Span::new(start, self.chars[k].pos));
                start = self.pos(k + 1);
            }
        }
        let end = match b.checked_sub(1).map(|last| self.chars[last]) {
            Some(last) if last.ch != '\n' => last.pos + last.len,
            _ => start,
        };
        lines.push(Span::new(start, end));
        Content {
            span: Span::new(self.pos(a), self.pos(b)),
            lines,
        }
    }

    fn boundary_before(&self, i: usize) -> bool {
        i == 0 || self.chars[i - 1].ch.is_whitespace()
    }

    fn escaped_len(&self, i: usize) -> usize {
        match self.ch(i + 1) {
            Some(next) if next.is_ascii_punctuation() => 2,
            _ => 1,
        }
    }

    fn run_len(&self, i: usize, ch: char) -> usize {
        self.chars[i..].iter().take_while(|c| c.ch == ch).count()
    }

    fn run(&mut self) {
        let mut i = 0;
        while let Some(ch) = self.ch(i) {
            i = match ch {
                '\\' => i + self.escaped_len(i),
                '`' => self.code_span(i),
                '$' => self.math(i),
                '<' => self.angle(i).unwrap_or(i + 1),
                '[' => self.push_opener(i, false),
                '!' if self.is(i + 1, '[') => self.push_opener(i + 1, true),
                ']' => self.close_bracket(i),
                '!' if self.tokens && self.boundary_before(i) => self.priority(i).unwrap_or(i + 1),
                '#' if self.boundary_before(i) => self.tag(i).unwrap_or(i + 1),
                '@' if self.tokens && self.boundary_before(i) && i >= self.token_fails_before => {
                    self.token(i)
                }
                _ => i + 1,
            };
        }
    }

    fn next_occurrence(&mut self, from: usize, seq: &'static str) -> Option<usize> {
        if !self.occurrences.contains_key(seq) {
            let found: Vec<usize> = (0..self.chars.len())
                .filter(|&j| self.starts_with(j, seq))
                .collect();
            self.occurrences.insert(seq, found);
        }
        let found = self.occurrences.get(seq)?;
        let k = found.partition_point(|&j| j < from);
        found.get(k).map(|&j| j + seq.chars().count())
    }

    fn code_span(&mut self, i: usize) -> usize {
        let open = self.run_len(i, '`');
        if self.code_runs.is_none() {
            let mut runs: HashMap<usize, Vec<usize>> = HashMap::new();
            let mut j = 0;
            while j < self.chars.len() {
                if self.chars[j].ch == '`' {
                    let len = self.run_len(j, '`');
                    runs.entry(len).or_default().push(j);
                    j += len;
                } else {
                    j += 1;
                }
            }
            self.code_runs = Some(runs);
        }
        let close = self.code_runs.as_ref().and_then(|runs| {
            let starts = runs.get(&open)?;
            let k = starts.partition_point(|&j| j <= i);
            starts.get(k).copied()
        });
        let Some(close) = close else {
            return i + open;
        };
        self.out.push(Inline::Code {
            span: self.span(i, close + open),
            content: self.content(i + open, close),
        });
        close + open
    }

    fn math(&mut self, i: usize) -> usize {
        if self.is(i + 1, '$') {
            if self.display_fails_from.is_some_and(|f| i >= f) {
                return i + 2;
            }
            let mut j = i + 2;
            while let Some(ch) = self.ch(j) {
                match ch {
                    '\\' => j += 2,
                    '$' if self.is(j + 1, '$') => {
                        self.out.push(Inline::Math {
                            span: self.span(i, j + 2),
                            content: self.content(i + 2, j),
                            display: true,
                        });
                        return j + 2;
                    }
                    _ => j += 1,
                }
            }
            self.display_fails_from = Some(i);
            return i + 2;
        }
        if self.ch(i + 1).is_none_or(char::is_whitespace)
            || self.math_fails_from.is_some_and(|f| i >= f)
        {
            return i + 1;
        }
        let mut j = i + 1;
        while let Some(ch) = self.ch(j) {
            match ch {
                '\\' => j += 2,
                '$' if !self.chars[j - 1].ch.is_whitespace()
                    && !self.ch(j + 1).is_some_and(|c| c.is_ascii_digit()) =>
                {
                    self.out.push(Inline::Math {
                        span: self.span(i, j + 1),
                        content: self.content(i + 1, j),
                        display: false,
                    });
                    return j + 1;
                }
                _ => j += 1,
            }
        }
        self.math_fails_from = Some(i);
        i + 1
    }

    fn angle(&mut self, i: usize) -> Option<usize> {
        if let Some(end) = self.autolink_end(i) {
            self.out.push(Inline::Autolink {
                span: self.span(i, end),
                target: self.span(i + 1, end - 1),
            });
            return Some(end);
        }
        let end = self.html_end(i)?;
        self.out.push(Inline::Html {
            span: self.span(i, end),
        });
        Some(end)
    }

    fn autolink_end(&self, i: usize) -> Option<usize> {
        let mut j = i + 1;
        if !self.ch(j).is_some_and(|c| c.is_ascii_alphabetic()) {
            return None;
        }
        while self
            .ch(j)
            .is_some_and(|c| c.is_ascii_alphanumeric() || matches!(c, '+' | '.' | '-'))
        {
            j += 1;
        }
        let scheme = j - (i + 1);
        if !(2..=32).contains(&scheme) || !self.is(j, ':') {
            return None;
        }
        j += 1;
        loop {
            match self.ch(j)? {
                '>' => return Some(j + 1),
                c if c == '<' || c.is_ascii_control() || c.is_whitespace() => return None,
                _ => j += 1,
            }
        }
    }

    fn skip_ws(&self, mut j: usize) -> usize {
        while self.ch(j).is_some_and(char::is_whitespace) {
            j += 1;
        }
        j
    }

    fn tag_name_end(&self, i: usize) -> Option<usize> {
        if !self.ch(i).is_some_and(|c| c.is_ascii_alphabetic()) {
            return None;
        }
        let mut j = i + 1;
        while self
            .ch(j)
            .is_some_and(|c| c.is_ascii_alphanumeric() || c == '-')
        {
            j += 1;
        }
        Some(j)
    }

    fn html_end(&mut self, i: usize) -> Option<usize> {
        if self.starts_with(i, "<!--") {
            if self.starts_with(i, "<!-->") {
                return Some(i + 5);
            }
            if self.starts_with(i, "<!--->") {
                return Some(i + 6);
            }
            return self.next_occurrence(i + 4, "-->");
        }
        if self.starts_with(i, "<![CDATA[") {
            return self.next_occurrence(i + 9, "]]>");
        }
        if self.starts_with(i, "<!") {
            return if self.ch(i + 2).is_some_and(|c| c.is_ascii_alphabetic()) {
                self.next_occurrence(i + 2, ">")
            } else {
                None
            };
        }
        if self.starts_with(i, "<?") {
            return self.next_occurrence(i + 2, "?>");
        }
        if self.starts_with(i, "</") {
            let j = self.skip_ws(self.tag_name_end(i + 2)?);
            return self.is(j, '>').then_some(j + 1);
        }
        let mut j = self.tag_name_end(i + 1)?;
        loop {
            let k = self.skip_ws(j);
            if self.is(k, '>') {
                return Some(k + 1);
            }
            if self.starts_with(k, "/>") {
                return Some(k + 2);
            }
            if k == j {
                return None;
            }
            j = self.attribute_end(k)?;
        }
    }

    fn attribute_end(&mut self, i: usize) -> Option<usize> {
        let first = self.ch(i)?;
        if !(first.is_ascii_alphabetic() || first == '_' || first == ':') {
            return None;
        }
        let mut j = i + 1;
        while self
            .ch(j)
            .is_some_and(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | ':' | '-'))
        {
            j += 1;
        }
        let k = self.skip_ws(j);
        if !self.is(k, '=') {
            return Some(j);
        }
        let v = self.skip_ws(k + 1);
        match self.ch(v)? {
            '"' => self.next_occurrence(v + 1, "\""),
            '\'' => self.next_occurrence(v + 1, "'"),
            _ => {
                let mut e = v;
                while self.ch(e).is_some_and(|c| {
                    !c.is_whitespace() && !matches!(c, '"' | '\'' | '=' | '<' | '>' | '`')
                }) {
                    e += 1;
                }
                (e > v).then_some(e)
            }
        }
    }

    fn push_opener(&mut self, bracket: usize, image: bool) -> usize {
        self.openers.push(Opener { bracket, image });
        bracket + 1
    }

    fn close_bracket(&mut self, close: usize) -> usize {
        let Some(opener) = self.openers.pop() else {
            return close + 1;
        };
        let active = opener.image || self.openers.len() >= self.inactive_below;
        self.inactive_below = self.inactive_below.min(self.openers.len());
        if !active {
            return close + 1;
        }
        let Some(dest) = self.destination(close + 1) else {
            return close + 1;
        };
        let start = if opener.image {
            opener.bracket - 1
        } else {
            opener.bracket
        };
        self.out.push(Inline::Link {
            span: self.span(start, dest.end),
            image: opener.image,
            label: self.span(opener.bracket + 1, close),
            target: dest.target,
            angle: dest.angle,
            title: dest.title,
        });
        if !opener.image {
            self.inactive_below = self.openers.len();
        }
        dest.end
    }

    fn destination(&mut self, paren: usize) -> Option<Destination> {
        if !self.is(paren, '(') {
            return None;
        }
        let mut j = self.skip_ws(paren + 1);
        let (target, angle) = if self.is(j, '<') {
            let start = j + 1;
            let mut k = start;
            loop {
                match self.ch(k)? {
                    '\\' => k += self.escaped_len(k),
                    '>' => break,
                    '<' | '\n' => return None,
                    _ => k += 1,
                }
            }
            j = k + 1;
            (self.span(start, k), true)
        } else {
            let start = j;
            j = self.bare_target_end(start)?;
            (self.span(start, j), false)
        };
        let after_target = j;
        j = self.skip_ws(j);
        let mut title = None;
        if j > after_target
            && let Some(q) = self.ch(j).filter(|c| matches!(c, '"' | '\'' | '('))
        {
            let close_q = if q == '(' { ')' } else { q };
            let start = j + 1;
            let mut k = start;
            loop {
                match self.ch(k)? {
                    '\\' => k += self.escaped_len(k),
                    c if c == close_q => break,
                    '(' if q == '(' => return None,
                    _ => k += 1,
                }
            }
            title = Some(self.span(start, k));
            j = self.skip_ws(k + 1);
        }
        if !self.is(j, ')') {
            return None;
        }
        Some(Destination {
            target,
            angle,
            title,
            end: j + 1,
        })
    }

    fn bare_target_end(&mut self, start: usize) -> Option<usize> {
        let parens = self.parens.get_or_insert_with(|| Parens::new(&self.chars));
        let mut j = start;
        loop {
            #[cfg(test)]
            self.steps.set(self.steps.get() + 1);
            j = parens.next_special.get(j).copied().unwrap_or(j);
            match self.chars.get(j).map(|c| c.ch) {
                Some('(') => j = parens.closing[j]? + 1,
                _ => return Some(j),
            }
        }
    }

    fn word_end(&self, from: usize) -> usize {
        let mut j = from;
        while self.ch(j).is_some_and(is_tag_char) {
            j += 1;
        }
        j
    }

    fn tag(&mut self, i: usize) -> Option<usize> {
        let end = self.word_end(i + 1);
        if !self.chars[i + 1..end].iter().any(|c| is_letter(c.ch)) {
            return None;
        }
        let name: String = self.chars[i + 1..end].iter().map(|c| c.ch).collect();
        self.out.push(Inline::Tag {
            span: self.span(i, end),
            name: self.span(i + 1, end),
            normalized: normalize_tag(&name),
        });
        Some(end)
    }

    fn priority(&mut self, i: usize) -> Option<usize> {
        let end = self.word_end(i + 1);
        let word: String = self.chars[i + 1..end].iter().map(|c| c.ch).collect();
        let level = match word.as_str() {
            "high" => Priority::High,
            "med" => Priority::Med,
            "low" => Priority::Low,
            _ => return None,
        };
        self.out.push(Inline::Priority {
            span: self.span(i, end),
            level,
        });
        Some(end)
    }

    fn token(&mut self, i: usize) -> usize {
        let mut j = i + 1;
        while self.ch(j).is_some_and(|c| c.is_ascii_lowercase()) {
            j += 1;
        }
        if j == i + 1 || !self.is(j, '(') {
            return i + 1;
        }
        let arg_start = j + 1;
        let mut k = arg_start;
        loop {
            match self.ch(k) {
                Some(')') => break,
                Some('\n') | None => {
                    self.token_fails_before = k;
                    return i + 1;
                }
                Some(_) => k += 1,
            }
        }
        self.out.push(Inline::TaskToken {
            span: self.span(i, k + 1),
            name: self.span(i + 1, j),
            arg: self.span(arg_start, k),
        });
        k + 1
    }
}

impl Parens {
    fn new(chars: &[C]) -> Self {
        const MAX_DEPTH: usize = 32;
        let n = chars.len();
        let mut escaped = vec![false; n];
        let mut i = 0;
        while i < n {
            if chars[i].ch == '\\'
                && chars
                    .get(i + 1)
                    .is_some_and(|c| c.ch.is_ascii_punctuation())
            {
                escaped[i + 1] = true;
                i += 2;
            } else {
                i += 1;
            }
        }
        let breaks = |c: char| c.is_whitespace() || c.is_ascii_control();
        let mut closing = vec![None; n];
        let mut open: Vec<(usize, usize)> = Vec::new();
        for (k, c) in chars.iter().enumerate() {
            match c.ch {
                c if breaks(c) => open.clear(),
                '(' if !escaped[k] => open.push((k, 0)),
                ')' if !escaped[k] => {
                    if let Some((at, height)) = open.pop() {
                        if height < MAX_DEPTH {
                            closing[at] = Some(k);
                        }
                        if let Some(parent) = open.last_mut() {
                            parent.1 = parent.1.max(height + 1);
                        }
                    }
                }
                _ => {}
            }
        }
        let mut next_special = vec![n; n + 1];
        for k in (0..n).rev() {
            let c = chars[k].ch;
            next_special[k] = if breaks(c) || (matches!(c, '(' | ')') && !escaped[k]) {
                k
            } else {
                next_special[k + 1]
            };
        }
        Self {
            next_special,
            closing,
        }
    }
}

struct Destination {
    target: Span,
    angle: bool,
    title: Option<Span>,
    end: usize,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lines::{content_end, lines};
    use proptest::prelude::*;

    const STEPS_PER_CHAR: usize = 16;

    const ADVERSARIAL: &[&str] = &[
        "[a](b) [",
        "[a](b) [\n",
        "[",
        "](x",
        "[](x",
        "[](x(",
        "[](x()",
        "[]((",
        "[](<x",
        "[](x \"",
        "[](x '",
        "[](x (",
        "[](x \"\" ",
        "![[a](b)",
        "[![a](b)",
        "$",
        "$$",
        "$ a",
        "\\$$",
        "`",
        "``a",
        "#a",
        "@a(",
        "@a(b\n",
        "<a",
        "<a x=\"",
        "<a x='",
        "<a x=\" y='",
        "<!--",
        "<![CDATA[",
        "<?",
        "<!a",
        "<a:",
        "\\(",
        "\\",
    ];

    fn steps(text: &str, tokens: bool) -> usize {
        let segments: Vec<Span> = lines(text, 0, text.len())
            .map(|(start, _)| Span::new(start, content_end(text, start)))
            .collect();
        scan_counted(text, &segments, tokens).1
    }

    fn assert_linear(text: &str) {
        let chars = text.chars().count().max(1);
        for tokens in [false, true] {
            let work = steps(text, tokens);
            assert!(
                work <= STEPS_PER_CHAR * chars,
                "{work} steps for {chars} chars of {:?}",
                &text[..text.len().min(60)]
            );
        }
    }

    #[test]
    fn adversarial_inline_shapes_scan_in_linear_work() {
        for unit in ADVERSARIAL {
            for count in [500, 2000] {
                assert_linear(&unit.repeat(count));
            }
        }
        for open in ADVERSARIAL {
            for close in ADVERSARIAL {
                assert_linear(&format!("{}{}", open.repeat(400), close.repeat(400)));
            }
        }
    }

    #[test]
    fn deep_parentheses_and_nested_brackets_scan_in_linear_work() {
        for depth in [10, 31, 32, 33, 2000] {
            let nest = format!("{}{}", "(".repeat(depth), ")".repeat(depth));
            assert_linear(&format!(
                "{}{}",
                "[".repeat(500),
                format!("](x{nest}").repeat(500)
            ));
            assert_linear(&format!("[a](x{nest})"));
        }
    }

    fn fragment() -> impl Strategy<Value = &'static str> {
        prop::sample::select(vec![
            "[", "]", "(", ")", "![", "<", ">", "\"", "'", "\\", "$", "$$", "`", "``", "#a", "@a(",
            "!high", " ", "\n", "a", "<a ", "x=", "<!--", "-->", "<?", "?>", "]]>", "](",
        ])
    }

    proptest! {
        #![proptest_config(ProptestConfig { cases: 300, failure_persistence: None, ..ProptestConfig::default() })]

        #[test]
        fn random_inline_soup_scans_in_linear_work(
            parts in prop::collection::vec(fragment(), 1..40),
            repeat in 1usize..200,
        ) {
            let text = parts.concat().repeat(repeat);
            let chars = text.chars().count().max(1);
            for tokens in [false, true] {
                prop_assert!(steps(&text, tokens) <= STEPS_PER_CHAR * chars);
            }
        }

        #[test]
        fn label_inlines_and_links_never_straddle(parts in prop::collection::vec(fragment(), 1..30)) {
            let text = parts.concat();
            let found = scan(&text, &[Span::new(0, text.len())], true);
            let mut labels: Vec<Span> = Vec::new();
            let mut prev = Span::new(0, 0);
            for inline in &found {
                let span = inline.span();
                prop_assert!(span.start >= prev.start);
                labels.retain(|l| span.start < l.end);
                if let Some(label) = labels.last() {
                    prop_assert!(label.start <= span.start && span.end <= label.end);
                }
                if let Inline::Link { label, .. } = inline {
                    labels.push(*label);
                }
                prev = span;
            }
        }
    }
}
