#[cfg(test)]
use std::collections::HashMap;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use pulldown_cmark::{CodeBlockKind, Event, Options, Parser, Tag, TagEnd};

use crate::inline;
use crate::lines::{content_end, is_blank, line_start, lines, next_line_start};
use crate::model::{Block, BlockKind, Content, ListItem, Span, Task, TaskState};

pub(crate) const INITIAL_WINDOW: usize = 16 * 1024;

const MAX_FIXES_PER_OPENER: u8 = 4;

const EXACT_FED_PER_BYTE: usize = 64;

pub const MAX_NESTING: usize = 64;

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
    NestingLimit,
}

#[derive(Debug)]
struct Raw {
    kind: RawKind,
    start: usize,
    end: usize,
    children: Vec<Raw>,
    code_end: Option<usize>,
    lines: Vec<Span>,
    open_paragraph: bool,
    synthetic: bool,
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
            synthetic: false,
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

fn close_open_paragraph(stack: &mut [Raw]) {
    if let Some(top) = stack.last_mut() {
        top.open_paragraph = false;
    }
}

fn attach(stack: &mut [Raw], roots: &mut Vec<Raw>, node: Raw) {
    match stack.last_mut() {
        Some(parent) => parent.children.push(node),
        None => roots.push(node),
    }
}

fn on_inline(window: &str, base: usize, stack: &mut [Raw], local: usize, end: usize) {
    let Some(top) = stack.last_mut() else {
        return;
    };
    match top.kind {
        RawKind::FencedCode | RawKind::IndentedCode | RawKind::Html => {
            if matches!(top.kind, RawKind::FencedCode | RawKind::IndentedCode) {
                top.code_end = Some(top.code_end.map_or(end, |e| e.max(end)));
            }
            let bytes = window.as_bytes();
            let mut start = base + local;
            while start < end {
                let stop = bytes[start - base..end - base]
                    .iter()
                    .position(|&b| b == b'\n')
                    .map_or(end, |i| start + i + 1);
                match top.lines.last_mut() {
                    Some(line) if bytes[line.end - base - 1] != b'\n' => line.end = stop,
                    _ => top.lines.push(Span::new(start, stop)),
                }
                start = stop;
            }
        }
        RawKind::Item => {
            if top.open_paragraph {
                if let Some(paragraph) = top.children.last_mut() {
                    paragraph.end = paragraph.end.max(end);
                }
            } else {
                let escaped = local > 0 && window.as_bytes()[local - 1] == b'\\';
                let start = base + local - usize::from(escaped);
                top.children.push(Raw::new(RawKind::Paragraph, start, end));
                top.open_paragraph = true;
            }
        }
        _ => {}
    }
}

#[cfg(test)]
thread_local! {
    static BYTES_FED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn bytes_fed() -> usize {
    BYTES_FED.with(std::cell::Cell::get)
}

fn raw_tree(window: &str, base: usize) -> Vec<Raw> {
    #[cfg(test)]
    BYTES_FED.with(|c| c.set(c.get() + window.len()));
    let mut roots = Vec::new();
    let mut stack: Vec<Raw> = Vec::new();
    let mut hidden = 0usize;
    for (event, range) in Parser::new_ext(window, Options::empty()).into_offset_iter() {
        let (start, end) = (base + range.start, base + range.end);
        match event {
            Event::Start(tag) => match block_kind(&tag) {
                Some(_) if hidden > 0 => hidden += 1,
                Some(kind) => {
                    close_open_paragraph(&mut stack);
                    let start = if matches!(window.as_bytes().get(range.start), Some(b'\n' | b'\r'))
                    {
                        base + next_line_start(window, range.start)
                    } else {
                        start
                    };
                    let kind = if stack.len() >= MAX_NESTING {
                        hidden = 1;
                        RawKind::NestingLimit
                    } else {
                        kind
                    };
                    stack.push(Raw::new(kind, start, end.max(start)));
                }
                None => on_inline(window, base, &mut stack, range.start, end),
            },
            Event::End(tag) if is_block_end(&tag) && hidden > 1 => hidden -= 1,
            Event::End(tag) if is_block_end(&tag) => {
                hidden = 0;
                if let Some(mut node) = stack.pop() {
                    if let (RawKind::List(_), Some(last)) = (node.kind, node.children.last()) {
                        node.end = last.end;
                    }
                    attach(&mut stack, &mut roots, node);
                }
            }
            Event::Rule => {
                close_open_paragraph(&mut stack);
                attach(&mut stack, &mut roots, Raw::new(RawKind::Rule, start, end));
            }
            _ => on_inline(window, base, &mut stack, range.start, end),
        }
    }
    while let Some(node) = stack.pop() {
        attach(&mut stack, &mut roots, node);
    }
    roots
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Mask {
    close: Option<usize>,
    end: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Fix {
    Remove,
    Inert,
    Shrink(usize),
    Add,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Problem {
    at: usize,
    fix: Fix,
}

struct Audit {
    problems: Vec<Problem>,
    boundary: Option<Problem>,
    seen: Vec<usize>,
    grown: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Opener {
    line: usize,
    marker_start: usize,
    marker_end: usize,
    item: bool,
}

#[derive(Clone, Debug)]
struct Frontier {
    at: usize,
    stack: Vec<Opener>,
    content: usize,
    top_level: bool,
    paragraph_open: bool,
}

struct Leaf {
    start: usize,
    end: usize,
    paragraph: bool,
    path: Vec<usize>,
}

#[derive(Clone, Copy)]
enum Check {
    Monotone,
    Restart,
    Apply,
    Audit,
    Boundary,
    Stuck,
    Inert,
    Grown,
}

struct Marks {
    masks: BTreeMap<usize, Mask>,
    inert: BTreeSet<usize>,
    stuck: BTreeSet<usize>,
    fixes: BTreeMap<usize, u8>,
}

pub(crate) struct BlockParser<'a> {
    src: &'a str,
    pos: usize,
    window: usize,
    #[cfg(test)]
    sequential: bool,
    masks: BTreeMap<usize, Mask>,
    inert: BTreeSet<usize>,
    stuck: BTreeSet<usize>,
    fixes: BTreeMap<usize, u8>,
    no_closer_from: Option<usize>,
    exact_fed: usize,
    ready: VecDeque<Block>,
    #[cfg(test)]
    parsed: usize,
    #[cfg(test)]
    fallbacks: usize,
    #[cfg(test)]
    checks: [usize; 8],
    #[cfg(test)]
    probes: usize,
    #[cfg(test)]
    choose_last: bool,
    #[cfg(test)]
    flip_fix: bool,
    #[cfg(test)]
    fake_inert: bool,
    #[cfg(test)]
    shrink_short: bool,
    #[cfg(test)]
    refuse_restarts: bool,
    #[cfg(test)]
    old_restart_rule: bool,
    #[cfg(test)]
    stuck_hits: usize,
    #[cfg(test)]
    grown: usize,
    #[cfg(test)]
    laws: Option<Laws>,
    #[cfg(test)]
    tape: Option<Tape>,
}

#[cfg(test)]
#[derive(Default)]
struct Tape {
    views: BTreeMap<String, String>,
    restarts: BTreeMap<String, String>,
    verifies: BTreeMap<String, String>,
    conflicts: Vec<String>,
}

#[cfg(test)]
#[derive(Default)]
struct Laws {
    succ: HashMap<Option<usize>, BTreeSet<Option<usize>>>,
    absorbed: usize,
    below_changed_any_leaf: usize,
    regions: Vec<(usize, usize)>,
    site_lines: HashMap<usize, BTreeSet<usize>>,
    last_site: usize,
    first_not_add: usize,
    backward: usize,
    below_changed: usize,
    near: usize,
    appeared: usize,
    snapshots: Vec<Vec<usize>>,
    stall_lines: usize,
    failures: Vec<String>,
    line_fix_starts: usize,
    sequential: Option<Vec<Block>>,
    widths: Vec<String>,
    deepest: usize,
}

fn skip_spaces(src: &str, mut i: usize) -> usize {
    let bytes = src.as_bytes();
    while i < bytes.len() && (bytes[i] == b' ' || bytes[i] == b'\t') {
        i += 1;
    }
    i
}

struct Shadow {
    text: String,
    start: usize,
    tabs: Vec<(usize, usize, usize)>,
}

impl Shadow {
    fn src(&self, p: usize) -> usize {
        let k = self.tabs.partition_point(|&(at, _, _)| at <= p);
        match k.checked_sub(1).map(|i| self.tabs[i]) {
            None => self.start + p,
            Some((at, tab, width)) if p < at + width => tab + usize::from(p > at),
            Some((at, tab, width)) => tab + 1 + (p - at - width),
        }
    }
}

fn expand_tabs(bytes: &[u8], start: usize) -> (String, Vec<(usize, usize, usize)>) {
    let mut out = Vec::with_capacity(bytes.len());
    let mut tabs = Vec::new();
    let mut column = 0usize;
    for (i, &b) in bytes.iter().enumerate() {
        match b {
            b'\t' => {
                let width = 4 - column % 4;
                tabs.push((out.len(), start + i, width));
                out.extend(std::iter::repeat_n(b' ', width));
                column += width;
            }
            b'\n' => {
                out.push(b);
                column = 0;
            }
            _ => {
                out.push(b);
                if b & 0xC0 != 0x80 {
                    column += 1;
                }
            }
        }
    }
    let text =
        String::from_utf8(out).expect("expanding tabs replaces an ASCII byte with ASCII bytes");
    (text, tabs)
}

fn remap(nodes: &mut [Raw], place: &dyn Fn(usize) -> usize) {
    for node in nodes.iter_mut() {
        node.start = place(node.start);
        node.end = place(node.end);
        node.code_end = node.code_end.map(place);
        for line in &mut node.lines {
            *line = Span::new(place(line.start), place(line.end));
        }
        remap(&mut node.children, place);
    }
}

fn mark_synthetic(nodes: &mut Vec<Raw>, anchor: usize) {
    nodes.retain(|node| {
        node.start >= anchor
            || matches!(
                node.kind,
                RawKind::BlockQuote | RawKind::Item | RawKind::List(_)
            )
    });
    for node in nodes.iter_mut() {
        node.synthetic = node.start < anchor;
        mark_synthetic(&mut node.children, anchor);
    }
}

fn parse_shadow(shadow: &Shadow) -> Vec<Raw> {
    let mut roots = raw_tree(&shadow.text, 0);
    remap(&mut roots, &|p| shadow.src(p));
    roots
}

fn skip_prefix(src: &str, mut i: usize) -> usize {
    let bytes = src.as_bytes();
    while bytes
        .get(i)
        .is_some_and(|b| matches!(b, b' ' | b'\t' | b'>'))
    {
        i += 1;
    }
    i
}

fn markers_only(line: &str) -> bool {
    let bytes = line.as_bytes();
    let mut i = 0;
    loop {
        while bytes
            .get(i)
            .is_some_and(|b| matches!(b, b' ' | b'\t' | b'>' | b'\r' | b'\n'))
        {
            i += 1;
        }
        let mut j = i;
        while bytes.get(j).is_some_and(u8::is_ascii_digit) {
            j += 1;
        }
        let marker = match bytes.get(j) {
            Some(b'.' | b')') if j > i => j + 1,
            Some(b'-' | b'+' | b'*') if j == i => j + 1,
            None => return true,
            _ => return false,
        };
        if !bytes
            .get(marker)
            .is_none_or(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n'))
        {
            return false;
        }
        i = marker;
    }
}

fn path_to(mut nodes: &[Raw], at: usize) -> Vec<usize> {
    let mut path = Vec::new();
    while let Some(i) = nodes.iter().position(|n| n.start <= at && at < n.end) {
        path.push(i);
        nodes = &nodes[i].children;
    }
    path
}

fn collect_leaves(nodes: &[Raw], path: &mut Vec<usize>, out: &mut Vec<Leaf>) {
    for (i, node) in nodes.iter().enumerate() {
        path.push(i);
        if node.children.is_empty() {
            if !node.synthetic {
                out.push(Leaf {
                    start: node.start,
                    end: node.end,
                    paragraph: node.kind == RawKind::Paragraph,
                    path: path.clone(),
                });
            }
        } else {
            collect_leaves(&node.children, path, out);
        }
        path.pop();
    }
}

fn last_leaf(mut node: &Raw) -> &Raw {
    while let Some(child) = node.children.last() {
        node = child;
    }
    node
}

fn trim_eol(src: &str, line: Span) -> Span {
    let bytes = src.as_bytes();
    let mut end = line.end;
    while end > line.start && matches!(bytes[end - 1], b'\n' | b'\r') {
        end -= 1;
    }
    Span::new(line.start, end)
}

impl<'a> BlockParser<'a> {
    pub(crate) fn new(src: &'a str, start: usize) -> Self {
        Self::with_window(src, start, INITIAL_WINDOW)
    }

    #[cfg(test)]
    pub(crate) fn with_settings(
        src: &'a str,
        start: usize,
        window: usize,
        sequential: bool,
    ) -> Self {
        let mut parser = Self::with_window(src, start, window);
        parser.sequential = sequential;
        parser
    }

    #[cfg(test)]
    fn fired(&mut self, check: Check) {
        self.checks[check as usize] += 1;
    }

    #[cfg(not(test))]
    fn fired(&mut self, _check: Check) {}

    #[cfg(test)]
    fn corrupt_choice(&self, problems: impl Iterator<Item = Problem>) -> Option<Problem> {
        if self.choose_last {
            problems.max()
        } else {
            problems.min()
        }
    }

    #[cfg(test)]
    fn corrupt_fix(&self, problem: Problem) -> Problem {
        match problem.fix {
            Fix::Add if self.flip_fix => Problem {
                fix: Fix::Remove,
                ..problem
            },
            Fix::Add if self.fake_inert => Problem {
                fix: Fix::Inert,
                ..problem
            },
            _ => problem,
        }
    }

    fn with_window(src: &'a str, start: usize, window: usize) -> Self {
        Self {
            src,
            pos: start,
            window: window.max(1),
            #[cfg(test)]
            sequential: false,
            masks: BTreeMap::new(),
            inert: BTreeSet::new(),
            stuck: BTreeSet::new(),
            fixes: BTreeMap::new(),
            no_closer_from: None,
            exact_fed: 0,
            ready: VecDeque::new(),
            #[cfg(test)]
            parsed: 0,
            #[cfg(test)]
            fallbacks: 0,
            #[cfg(test)]
            checks: [0; 8],
            #[cfg(test)]
            probes: 0,
            #[cfg(test)]
            choose_last: false,
            #[cfg(test)]
            flip_fix: false,
            #[cfg(test)]
            fake_inert: false,
            #[cfg(test)]
            shrink_short: false,
            #[cfg(test)]
            refuse_restarts: false,
            #[cfg(test)]
            old_restart_rule: false,
            #[cfg(test)]
            stuck_hits: 0,
            #[cfg(test)]
            grown: 0,
            #[cfg(test)]
            laws: None,
            #[cfg(test)]
            tape: None,
        }
    }

    #[cfg(test)]
    pub(crate) fn parsed_bytes(&self) -> usize {
        self.parsed
    }

    #[cfg(test)]
    pub(crate) fn fallbacks(&self) -> usize {
        self.fallbacks
    }

    #[cfg(test)]
    pub(crate) fn stuck_hits(&self) -> usize {
        self.stuck_hits
    }

    #[cfg(test)]
    fn full_leaf_lines(&self) -> Vec<usize> {
        let shadow = self.shadow(0, self.src.len());
        let roots = parse_shadow(&shadow);
        let mut leaves = Vec::new();
        collect_leaves(&roots, &mut Vec::new(), &mut leaves);
        let mut lines: Vec<usize> = leaves
            .iter()
            .map(|l| line_start(self.src, l.start))
            .collect();
        lines.dedup();
        lines
    }

    #[cfg(test)]
    fn plain_leaf_lines(&self) -> Vec<usize> {
        fn walk(src: &str, nodes: &[Raw], out: &mut Vec<usize>) {
            for node in nodes {
                if !node.children.is_empty() {
                    walk(src, &node.children, out);
                } else if !matches!(node.kind, RawKind::Item | RawKind::BlockQuote) {
                    out.push(line_start(src, node.start));
                }
            }
        }
        let roots = parse_shadow(&self.shadow(0, self.src.len()));
        let mut lines = Vec::new();
        walk(self.src, &roots, &mut lines);
        lines.dedup();
        lines
    }

    #[cfg(test)]
    fn note_successors(laws: &mut Laws, lines: &[usize]) {
        let keys = std::iter::once(None).chain(lines.iter().copied().map(Some));
        let values = lines.iter().copied().map(Some).chain(std::iter::once(None));
        for (key, value) in keys.zip(values) {
            let set = laws.succ.entry(key).or_default();
            set.insert(value);
            laws.absorbed = laws.absorbed.max(set.len() - 1);
        }
    }

    #[cfg(test)]
    fn observe_fix(&mut self, restart: usize, problem: Problem, before: &(Vec<usize>, Vec<usize>)) {
        let plain_after = self.plain_leaf_lines();
        let (before, plain_before) = (&before.0, &before.1);
        let after = self.full_leaf_lines();
        let first = self.fixes.get(&problem.at).copied() == Some(1);
        let site_line = line_start(self.src, problem.at);
        let Some(laws) = self.laws.as_mut() else {
            return;
        };
        let below = |lines: &[usize]| {
            lines
                .iter()
                .copied()
                .filter(|&l| l < site_line)
                .collect::<Vec<_>>()
        };
        if below(before) != below(&after) {
            laws.below_changed_any_leaf += 1;
        }
        if below(plain_before) != below(&plain_after) {
            laws.below_changed += 1;
        }
        let near = before
            .iter()
            .filter(|&&l| restart < l && l < site_line)
            .count();
        laws.near = laws.near.max(near);
        laws.appeared += after
            .iter()
            .filter(|&&l| restart <= l && l < problem.at && !before.contains(&l))
            .count();
        if first && problem.fix != Fix::Add {
            laws.first_not_add += 1;
        }
        if problem.at < laws.last_site {
            laws.backward += 1;
        }
        laws.last_site = problem.at;
        laws.site_lines
            .entry(site_line)
            .or_default()
            .insert(problem.at);
        laws.regions.push((restart, problem.at));
        Self::note_successors(laws, &after);
        laws.snapshots.push(after);
    }

    #[cfg(test)]
    fn check_widths(&mut self, frontier: &Frontier) {
        let expanded = |s: &str| expand_tabs(s.as_bytes(), 0).0.len();
        let src = self.src;
        let stack = &frontier.stack;
        let mut found = Vec::new();
        let mut i = 0;
        while i < stack.len() {
            let mut j = i;
            while j + 1 < stack.len() && stack[j + 1].line == stack[i].line {
                j += 1;
            }
            let opener = stack[j];
            let prefix = &src[opener.line..opener.marker_end];
            let with_tail = format!("{prefix}{}", self.tail(opener));
            let prefix_len = expanded(prefix);
            let tail_len = expanded(&with_tail) - prefix_len;
            if prefix_len > 17 * (j + 1) || tail_len > 5 {
                found.push(format!(
                    "opener {j} prefix {prefix_len} tail {tail_len} in {prefix:?}"
                ));
            }
            match stack.get(j + 1) {
                Some(next) => {
                    let sep = expanded(&src[next.line..next.marker_start]);
                    if sep > 17 * (j + 2) {
                        found.push(format!("separator {j} is {sep}"));
                    }
                }
                None if frontier.paragraph_open => {}
                None => {
                    if frontier.content > next_line_start(src, frontier.at) {
                        found.push(format!(
                            "frontier prefix {}..{} leaves its line",
                            frontier.at, frontier.content
                        ));
                    }
                }
            }
            i = j + 1;
        }
        if let Some(laws) = self.laws.as_mut() {
            laws.deepest = laws.deepest.max(stack.len());
            laws.widths.extend(found);
        }
    }

    #[cfg(test)]
    pub(crate) fn reference_now(&self) -> Vec<Block> {
        let len = self.src.len();
        let mut probe = BlockParser::with_window(self.src, 0, usize::MAX);
        probe.masks = self.masks.clone();
        probe.inert = self.inert.clone();
        probe.stuck = self.stuck.clone();
        let roots = parse_shadow(&probe.shadow(0, len));
        probe.commit(&roots, len, false);
        probe.ready.into_iter().collect()
    }

    #[cfg(test)]
    fn line_path_boundary(&self, pos: usize, law: &str) -> Option<String> {
        let mut probe = BlockParser::with_window(self.src, 0, usize::MAX);
        probe.masks = self.masks.clone();
        probe.inert = self.inert.clone();
        probe.stuck = self.stuck.clone();
        probe.fixes = self.fixes.clone();
        let line = line_start(self.src, pos);
        let mut applied = 0;
        while let Some(p) = probe.global_problems().into_iter().min() {
            if line_start(self.src, p.at) != line || applied > 4 * usize::from(MAX_FIXES_PER_OPENER)
            {
                break;
            }
            if !probe.apply(p) {
                return Some(format!("{law}: a fix on line {line} does not apply"));
            }
            applied += 1;
        }
        if !boundary_of(&probe.reference_now(), pos) {
            return Some(format!(
                "{law}: {pos} is not a boundary after {applied} fixes on its line"
            ));
        }
        if applied > 0 {
            return Some(String::new());
        }
        None
    }

    #[cfg(test)]
    fn check_line_path(&mut self, pos: usize, law: &str) {
        if self.laws.is_none() || pos >= self.src.len() {
            return;
        }
        match self.line_path_boundary(pos, law) {
            Some(failure) if failure.is_empty() => {
                if let Some(laws) = self.laws.as_mut() {
                    laws.line_fix_starts += 1;
                }
            }
            Some(failure) => self.law_failure(failure),
            None => {}
        }
    }

    #[cfg(test)]
    fn sequential_reference(&mut self) -> Vec<Block> {
        if let Some(laws) = self.laws.as_ref()
            && let Some(found) = &laws.sequential
        {
            return found.clone();
        }
        let found: Vec<Block> = BlockParser::with_settings(self.src, 0, usize::MAX, true).collect();
        if let Some(laws) = self.laws.as_mut() {
            laws.sequential = Some(found.clone());
        }
        found
    }

    #[cfg(test)]
    fn check_exact_settle(&mut self, first: Option<Problem>, settled_upto: usize) {
        if self.laws.is_none() {
            return;
        }
        let pos = self.pos;
        let global: Vec<Problem> = self
            .global_problems()
            .into_iter()
            .filter(|q| q.at >= pos)
            .collect();
        let wanted = global.iter().copied().min();
        let fine = match first {
            Some(p) => wanted == Some(p),
            None => global.iter().all(|q| q.at >= settled_upto),
        };
        if !fine {
            self.law_failure(format!(
                "exact_settle: chose {first:?}, document problems from {pos} are {global:?}"
            ));
        }
    }

    #[cfg(test)]
    fn check_exact_commit(&mut self, law: &str, pos0: usize, ready0: usize, limit: usize) {
        if self.laws.is_none() || self.pos == pos0 {
            return;
        }
        let reference = self.sequential_reference();
        let committed: Vec<Block> = self.ready.iter().skip(ready0).cloned().collect();
        let u = self.pos;
        if committed != segment(&reference, pos0, u) || !boundary_of(&reference, u) || u > limit {
            self.law_failure(format!(
                "{law}: commit of [{pos0}, {u}) is not the sequential segment within {limit}"
            ));
        }
    }

    #[cfg(test)]
    fn check_restored(&mut self, upto: usize) {
        if self.laws.is_none() {
            return;
        }
        let mut path = BlockParser::with_window(self.src, 0, usize::MAX);
        let mut steps = 0;
        while let Some(p) = path.global_problems().into_iter().min() {
            if p.at >= upto || steps > 64 * self.src.len() + 64 {
                break;
            }
            path.apply(p);
            steps += 1;
        }
        let high_masks = |m: &BTreeMap<usize, Mask>| -> Vec<(usize, Mask)> {
            m.range(upto..).map(|(&k, &v)| (k, v)).collect()
        };
        let last_below =
            |m: &BTreeMap<usize, Mask>| m.range(..upto).next_back().map(|(&k, &v)| (k, v));
        let same = high_masks(&self.masks) == high_masks(&path.masks)
            && last_below(&self.masks) == last_below(&path.masks)
            && self.inert.range(upto..).eq(path.inert.range(upto..))
            && self.stuck.range(upto..).eq(path.stuck.range(upto..))
            && self.fixes.range(upto..).eq(path.fixes.range(upto..));
        if !same {
            self.law_failure(format!(
                "check_ref: marks after a Phase B commit to {upto} are not Equiv to the reference path"
            ));
        }
    }

    #[cfg(test)]
    pub(crate) fn refuse_restarts(&mut self) {
        self.refuse_restarts = true;
    }

    #[cfg(test)]
    pub(crate) fn use_old_restart_rule(&mut self) {
        self.old_restart_rule = true;
    }

    #[cfg(test)]
    fn law_failure(&mut self, failure: String) {
        if let Some(laws) = self.laws.as_mut() {
            laws.failures.push(failure);
        }
    }

    #[cfg(test)]
    fn global_problems(&mut self) -> Vec<Problem> {
        let shadow = self.shadow(0, self.src.len());
        let roots = parse_shadow(&shadow);
        self.audit(&roots, roots.len(), 0, self.src.len()).problems
    }

    #[cfg(test)]
    fn check_choice(
        &mut self,
        r: usize,
        settled: usize,
        window: &[Problem],
        chosen: Option<Problem>,
        settles: bool,
    ) {
        let global = self.global_problems();
        let len = self.src.len();
        for q in window {
            let trusted = matches!(q.fix, Fix::Remove | Fix::Inert | Fix::Add);
            if q.at >= settled && trusted && !global.contains(q) {
                self.law_failure(format!("unsettled_trust: {q:?} is not a document problem"));
            }
        }
        let before_line_fixes = r == self.pos && !boundary_of(&self.reference_now(), r);
        if settles && !before_line_fixes {
            let seen: Vec<&Problem> = window.iter().filter(|q| q.at < settled).collect();
            let wanted: Vec<&Problem> = global
                .iter()
                .filter(|q| r <= q.at && q.at < settled)
                .collect();
            if seen != wanted {
                self.law_failure(format!(
                    "settled_view: window {seen:?}, document {wanted:?} in [{r}, {settled})"
                ));
            }
        }
        let first = global.iter().copied().filter(|q| q.at >= r).min();
        match chosen {
            Some(p) if first != Some(p) => {
                self.law_failure(format!(
                    "choose_some: chose {p:?}, first global at or after {r} is {first:?}"
                ));
            }
            None if settles => {
                if let Some(q) = global.iter().find(|q| q.at >= r && q.at < settled) {
                    self.law_failure(format!("choose_none: {q:?} lies in [{r}, {settled})"));
                }
            }
            _ => {}
        }
        for q in &global {
            if q.at >= len {
                self.law_failure(format!("first_lt: {q:?}"));
            }
            if q.fix == Fix::Add
                && self.masked_region_contains(q.at)
                && !global.iter().any(|e| e.at < q.at)
            {
                self.law_failure(format!("html_cover: {q:?}"));
            }
        }
    }

    #[cfg(test)]
    fn start_frontier(&self) -> Frontier {
        Frontier {
            at: self.pos,
            stack: Vec::new(),
            content: self.pos,
            top_level: true,
            paragraph_open: false,
        }
    }

    #[cfg(test)]
    fn tape_key(&self, frontier: &Frontier, end: usize) -> String {
        let mut key = format!("{}", self.masks.len());
        for (at, mask) in &self.masks {
            key.push_str(&format!(
                " {at} {} {} {}",
                u8::from(mask.close.is_some()),
                mask.close.unwrap_or(0),
                mask.end
            ));
        }
        format!("{key} {} {end}", Self::tape_frontier(frontier))
    }

    #[cfg(test)]
    fn tape_frontier(frontier: &Frontier) -> String {
        format!(
            "{} {} {} {} {}",
            frontier.at,
            u8::from(frontier.top_level),
            u8::from(frontier.paragraph_open),
            frontier.stack.len(),
            frontier.content - frontier.at
        )
    }

    #[cfg(test)]
    fn tape_kind(&self, nodes: &[Raw], i: usize) -> String {
        let node = &nodes[i];
        match node.kind {
            RawKind::Paragraph | RawKind::Heading(_) => "0 0 0".into(),
            RawKind::Html => {
                let first = skip_spaces(self.src, node.start);
                let follows = i > 0 && self.continues_paragraph(&nodes[i - 1], first);
                format!("1 {} {}", node.end, u8::from(follows))
            }
            _ => "2 0 0".into(),
        }
    }

    #[cfg(test)]
    fn tape_leaves(&self, nodes: &[Raw], out: &mut Vec<String>) {
        for (i, node) in nodes.iter().enumerate() {
            if node.children.is_empty() {
                if !node.synthetic {
                    out.push(format!("{} {}", node.start, self.tape_kind(nodes, i)));
                }
            } else {
                self.tape_leaves(&node.children, out);
            }
        }
    }

    #[cfg(test)]
    fn record_view(&mut self, frontier: &Frontier, end: usize, roots: &[Raw], fed: usize) {
        if self.laws.is_some() {
            let len = self.src.len();
            let mut starts = Vec::new();
            collect_leaves(roots, &mut Vec::new(), &mut starts);
            if let Some(leaf) = starts.iter().find(|leaf| leaf.start > len) {
                self.law_failure(format!("leaves_in: leaf at {}", leaf.start));
            }
            if let Some(leaf) = starts
                .iter()
                .find(|leaf| skip_spaces(self.src, leaf.start) < leaf.start)
            {
                self.law_failure(format!("skip_ge: leaf at {}", leaf.start));
            }
            if frontier.stack.is_empty()
                && !frontier.paragraph_open
                && let Some(leaf) = starts.iter().find(|leaf| leaf.start < frontier.at)
            {
                self.law_failure(format!(
                    "parse_local: leaf at {} before the start {}",
                    leaf.start, frontier.at
                ));
            }
            if frontier.stack.is_empty()
                && !frontier.paragraph_open
                && let Some(root) = roots.iter().find(|root| {
                    !(frontier.at <= root.start && root.start < root.end && root.end <= len)
                })
            {
                self.law_failure(format!(
                    "roots_in: root {}..{} from {}",
                    root.start, root.end, frontier.at
                ));
            }
        }
        if self.tape.is_none() {
            return;
        }
        let key = self.tape_key(frontier, end);
        let mut leaves = Vec::new();
        self.tape_leaves(roots, &mut leaves);
        let mut value = format!("{}", leaves.len());
        for leaf in &leaves {
            value.push_str(&format!(" {leaf}"));
        }
        value.push_str(&format!(" {}", roots.len()));
        for (i, root) in roots.iter().enumerate() {
            let leaf = match root.kind {
                RawKind::Paragraph | RawKind::Heading(_) | RawKind::Html => {
                    self.tape_kind(roots, i)
                }
                _ => "3 0 0".into(),
            };
            value.push_str(&format!(" {} {} {leaf}", root.start, root.end));
        }
        value.push_str(&format!(" {fed}"));
        if let Some(tape) = self.tape.as_mut() {
            Self::tape_put(&mut tape.views, &mut tape.conflicts, key, value);
        }
    }

    #[cfg(test)]
    fn record_restart(
        &mut self,
        frontier: &Frontier,
        end: usize,
        i: usize,
        found: Option<&Frontier>,
    ) {
        if self.laws.is_some()
            && let Some(f) = found
            && f.at > self.src.len()
        {
            self.law_failure(format!("restart_le: frontier at {}", f.at));
        }
        if self.tape.is_none() {
            return;
        }
        let key = format!("{} {i}", self.tape_key(frontier, end));
        let value = found.map_or("0".into(), |f| format!("1 {}", Self::tape_frontier(f)));
        if let Some(tape) = self.tape.as_mut() {
            Self::tape_put(&mut tape.restarts, &mut tape.conflicts, key, value);
        }
    }

    #[cfg(test)]
    fn tape_put(
        map: &mut BTreeMap<String, String>,
        conflicts: &mut Vec<String>,
        key: String,
        value: String,
    ) {
        match map.get(&key) {
            Some(old) if *old != value => conflicts.push(format!("{key}: {old} / {value}")),
            Some(_) => {}
            None => {
                map.insert(key, value);
            }
        }
    }

    fn shadow(&self, start: usize, end: usize) -> Shadow {
        self.shadow_with(start, end, &[])
    }

    fn shadow_with(&self, start: usize, end: usize, probes: &[usize]) -> Shadow {
        let src = self.src.as_bytes();
        let mut bytes = src[start..end].to_vec();
        let mut set = |at: usize, byte: u8| {
            if (start..end).contains(&at) {
                bytes[at - start] = byte;
            }
        };
        let overlapping = self.masks.range(..start).next_back().into_iter();
        for (&open, mask) in overlapping.chain(self.masks.range(start..end)) {
            set(open, b'<');
            set(open + 1, b'?');
            let masked_end = mask.close.unwrap_or(mask.end).min(end);
            let from = (open + 2).max(start);
            for (q, &byte) in src.iter().enumerate().take(masked_end).skip(from) {
                if byte == b'?' || (q == open + 2 && byte == b'>') {
                    set(q, b'x');
                }
            }
            if let Some(close) = mask.close {
                set(close, b'?');
                set(close + 1, b'>');
            }
        }
        for &at in probes {
            set(at, b'<');
            set(at + 1, b'?');
        }
        for at in start..end {
            if src[at] == b'\r' && src.get(at + 1) != Some(&b'\n') {
                set(at, b'\n');
            }
        }
        let (text, tabs) = expand_tabs(&bytes, start);
        Shadow { text, start, tabs }
    }

    fn find_closer(&mut self, from: usize) -> Option<usize> {
        if self.no_closer_from.is_some_and(|f| from >= f) {
            return None;
        }
        let bytes = self.src.as_bytes();
        let mut i = from;
        while i + 1 < bytes.len() {
            match bytes[i] {
                b'\\' => i += 2,
                b'$' if bytes[i + 1] == b'$' => return Some(i),
                _ => i += 1,
            }
        }
        self.no_closer_from = Some(from);
        None
    }

    fn opening(&mut self, first: usize) -> Option<Mask> {
        if !self.src[first..].starts_with("$$") {
            return None;
        }
        let close = self.find_closer(first + 2);
        let end = close.map_or(self.src.len(), |c| c + 2);
        let line_end = content_end(self.src, first);
        (end > line_end || is_blank(&self.src[end..line_end])).then_some(Mask { close, end })
    }

    fn continues_paragraph(&self, previous: &Raw, first: usize) -> bool {
        let leaf = last_leaf(previous);
        let last = leaf.end.saturating_sub(1).max(leaf.start);
        leaf.kind == RawKind::Paragraph
            && next_line_start(self.src, last) == line_start(self.src, first)
    }

    fn audit_nodes(&mut self, nodes: &[Raw], boundary: Option<usize>, audit: &mut Audit) {
        for (i, node) in nodes.iter().enumerate() {
            let first = skip_spaces(self.src, node.start);
            match node.kind {
                RawKind::Paragraph | RawKind::Heading(_) => {
                    let fix = if self.masks.contains_key(&first) {
                        audit.seen.push(first);
                        Some(Fix::Inert)
                    } else if self.inert.contains(&first) || self.stuck.contains(&first) {
                        None
                    } else {
                        self.opening(first).map(|_| Fix::Add)
                    };
                    audit
                        .problems
                        .extend(fix.map(|fix| Problem { at: first, fix }));
                }
                RawKind::Html => {
                    if let Some(mask) = self.masks.get(&first).copied() {
                        audit.seen.push(first);
                        let fix = if i > 0 && self.continues_paragraph(&nodes[i - 1], first) {
                            Some(Fix::Remove)
                        } else if node.end < mask.end {
                            Some(Fix::Shrink(node.end))
                        } else {
                            if mask.close.is_none() && node.end > mask.end {
                                audit.grown = true;
                                #[cfg(test)]
                                {
                                    self.grown += 1;
                                }
                            }
                            None
                        };
                        if let Some(fix) = fix {
                            let problem = Problem { at: first, fix };
                            audit.problems.push(problem);
                            if boundary == Some(i) && fix == Fix::Remove {
                                audit.boundary = Some(problem);
                            }
                        }
                    }
                }
                _ => {}
            }
            self.audit_nodes(&node.children, None, audit);
        }
    }

    fn audit(&mut self, roots: &[Raw], complete: usize, from: usize, end: usize) -> Audit {
        let mut audit = Audit {
            problems: Vec::new(),
            boundary: None,
            seen: Vec::new(),
            grown: false,
        };
        self.audit_nodes(roots, Some(complete), &mut audit);
        audit.seen.sort_unstable();
        for &at in self.masks.range(from..end).map(|(at, _)| at) {
            if audit.seen.binary_search(&at).is_err() {
                audit.problems.push(Problem {
                    at,
                    fix: Fix::Remove,
                });
            }
        }
        audit.problems.sort_unstable();
        audit
    }

    fn masked_region_contains(&self, at: usize) -> bool {
        self.masks
            .range(..at)
            .next_back()
            .is_some_and(|(_, mask)| mask.end > at)
    }

    fn insert_mask(&mut self, at: usize, mask: Mask) {
        let inside: Vec<usize> = self
            .masks
            .range(at + 1..mask.end)
            .map(|(&k, _)| k)
            .collect();
        for k in inside {
            self.masks.remove(&k);
        }
        self.masks.insert(at, mask);
    }

    fn apply(&mut self, problem: Problem) -> bool {
        let count = self.fixes.entry(problem.at).or_insert(0);
        *count = count.saturating_add(1);
        let applied = if *count > MAX_FIXES_PER_OPENER {
            self.masks.remove(&problem.at);
            #[cfg(test)]
            {
                self.stuck_hits += 1;
            }
            self.stuck.insert(problem.at)
        } else {
            self.change(problem)
        };
        if applied {
            self.inert.split_off(&(problem.at + 1));
        }
        applied
    }

    fn change(&mut self, problem: Problem) -> bool {
        match problem.fix {
            Fix::Remove => self.masks.remove(&problem.at).is_some(),
            Fix::Inert => {
                self.masks.remove(&problem.at);
                self.inert.insert(problem.at)
            }
            Fix::Shrink(end) => match self.masks.get_mut(&problem.at) {
                Some(mask) => {
                    mask.close = None;
                    mask.end = end;
                    #[cfg(test)]
                    if self.shrink_short && end > problem.at + 2 {
                        mask.end = end - 1;
                    }
                    true
                }
                None => false,
            },
            Fix::Add => {
                if self.masks.contains_key(&problem.at) || self.masked_region_contains(problem.at) {
                    return false;
                }
                match self.opening(problem.at) {
                    Some(mask) => {
                        self.insert_mask(problem.at, mask);
                        true
                    }
                    None => false,
                }
            }
        }
    }

    fn first_settled(
        &mut self,
        roots: &[Raw],
        complete: usize,
        end: usize,
    ) -> (Option<Problem>, bool) {
        let audit = self.audit(roots, complete, self.pos, end);
        let settled_end = roots
            .get(complete)
            .map_or(end, |next| line_start(self.src, next.start));
        let first = audit
            .problems
            .iter()
            .copied()
            .filter(|p| p.at < settled_end)
            .chain(audit.boundary)
            .min();
        (first, audit.grown)
    }

    fn fill(&mut self) {
        #[cfg(test)]
        if self.sequential {
            self.fill_sequentially();
            return;
        }
        #[cfg(test)]
        self.check_line_path(self.pos, "start_valid");
        #[cfg(test)]
        if self.laws.is_some() {
            let pos = self.pos;
            if !boundary_of(&self.sequential_reference(), pos) {
                self.law_failure(format!("start_valid: {pos} is not a sequential boundary"));
            }
        }
        let target = self.pos.saturating_add(self.window);
        let saved = self.save_marks();
        if let Some(upto) = self.decide(target)
            && self.phase_b(upto)
        {
            self.restore_marks(&saved, upto);
            #[cfg(test)]
            self.check_restored(upto);
            return;
        }
        self.restore_marks(&saved, self.pos);
        #[cfg(test)]
        {
            self.fallbacks += 1;
        }
        self.fill_exactly(target);
    }

    fn save_marks(&self) -> Marks {
        let pos = self.pos;
        Marks {
            masks: self.masks.range(pos..).map(|(&k, &v)| (k, v)).collect(),
            inert: self.inert.range(pos..).copied().collect(),
            stuck: self.stuck.range(pos..).copied().collect(),
            fixes: self.fixes.range(pos..).map(|(&k, &v)| (k, v)).collect(),
        }
    }

    fn restore_marks(&mut self, saved: &Marks, from: usize) {
        self.masks.split_off(&from);
        self.inert.split_off(&from);
        self.stuck.split_off(&from);
        self.fixes.split_off(&from);
        self.masks
            .extend(saved.masks.range(from..).map(|(&k, &v)| (k, v)));
        self.inert.extend(saved.inert.range(from..).copied());
        self.stuck.extend(saved.stuck.range(from..).copied());
        self.fixes
            .extend(saved.fixes.range(from..).map(|(&k, &v)| (k, v)));
    }

    fn phase_b(&mut self, upto: usize) -> bool {
        #[cfg(test)]
        self.check_line_path(self.pos, "phase_b");
        #[cfg(test)]
        let reference = self.laws.is_some().then(|| self.reference_now());
        #[cfg(test)]
        if let Some(reference) = &reference
            && !boundary_of(reference, upto)
        {
            self.law_failure(format!("top_bnd: {upto} splits a reference block"));
        }
        #[cfg(test)]
        let pos = self.pos;
        let end = if upto < self.src.len() {
            next_line_start(self.src, upto)
        } else {
            upto
        };
        let shadow = self.shadow(self.pos, end);
        #[cfg(test)]
        {
            self.parsed += shadow.text.len();
        }
        let roots = parse_shadow(&shadow);
        #[cfg(test)]
        self.record_view(&self.start_frontier(), end, &roots, shadow.text.len());
        let complete = roots.partition_point(|root| root.start < upto);
        let audit = self.audit(&roots, complete, self.pos, upto);
        if !self.clean_boundary(&roots[..complete], upto) {
            self.fired(Check::Boundary);
            return false;
        }
        if audit.problems.iter().any(|p| p.at < upto) {
            self.fired(Check::Audit);
            return false;
        }
        if audit.grown {
            self.fired(Check::Grown);
            return false;
        }
        if self.stuck.range(self.pos..upto).next().is_some() {
            self.fired(Check::Stuck);
            return false;
        }
        let inert: Vec<usize> = self.inert.range(self.pos..upto).copied().collect();
        if !inert.is_empty() && !self.inert_holds(&inert, end) {
            self.fired(Check::Inert);
            return false;
        }
        self.commit(&roots[..complete], upto, true);
        #[cfg(test)]
        if let Some(reference) = reference {
            let committed: Vec<Block> = self.ready.iter().cloned().collect();
            if committed != segment(&reference, pos, upto) || !boundary_of(&reference, upto) {
                self.law_failure(format!(
                    "check_sound: commit of [{pos}, {upto}) is not the segment at its marks"
                ));
            }
            let sequential: Vec<Block> =
                BlockParser::with_settings(self.src, 0, usize::MAX, true).collect();
            if committed != segment(&sequential, pos, upto) || !boundary_of(&sequential, upto) {
                self.law_failure(format!(
                    "clean_unique: commit of [{pos}, {upto}) is not the sequential segment"
                ));
            }
            let joined: Vec<Block> = segment(&reference, 0, pos)
                .into_iter()
                .chain(segment(&reference, pos, upto))
                .collect();
            if boundary_of(&reference, pos) && joined != segment(&reference, 0, upto) {
                self.law_failure(format!("chunk: [0, {pos}) and [{pos}, {upto}) do not join"));
            }
        }
        true
    }

    fn inert_holds(&mut self, inert: &[usize], end: usize) -> bool {
        #[cfg(test)]
        {
            self.probes += 1;
        }
        let shadow = self.shadow_with(self.pos, end, inert);
        #[cfg(test)]
        {
            self.parsed += shadow.text.len();
        }
        let roots = parse_shadow(&shadow);
        let mut starts = Vec::new();
        self.paragraph_starts(&roots, &mut starts);
        starts.sort_unstable();
        let holds = inert.iter().all(|q| starts.binary_search(q).is_ok());
        #[cfg(test)]
        if self.tape.is_some() {
            let mut key = format!(
                "{} {}",
                self.tape_key(&self.start_frontier(), end),
                inert.len()
            );
            for q in inert {
                key.push_str(&format!(" {q}"));
            }
            let value = format!("{} {}", u8::from(holds), shadow.text.len());
            if let Some(tape) = self.tape.as_mut() {
                Self::tape_put(&mut tape.verifies, &mut tape.conflicts, key, value);
            }
        }
        holds
    }

    fn paragraph_starts(&self, nodes: &[Raw], out: &mut Vec<usize>) {
        for node in nodes {
            if matches!(node.kind, RawKind::Paragraph | RawKind::Heading(_)) {
                out.push(skip_spaces(self.src, node.start));
            }
            self.paragraph_starts(&node.children, out);
        }
    }

    fn clean_boundary(&self, roots: &[Raw], upto: usize) -> bool {
        if upto <= self.pos || upto >= self.src.len() {
            return true;
        }
        let last_line =
            |root: &Raw| line_start(self.src, root.end.saturating_sub(1).max(root.start));
        if roots
            .iter()
            .any(|root| next_line_start(self.src, last_line(root)) > upto)
        {
            return false;
        }
        let previous = line_start(self.src, upto - 1);
        is_blank(&self.src[previous..upto])
            || roots.iter().any(|root| {
                line_start(self.src, root.start) <= previous && previous <= last_line(root)
            })
    }

    fn fill_exactly(&mut self, target: usize) {
        let len = self.src.len();
        let mut width = self.window;
        while self.pos < len && self.pos < target {
            if self.exact_fed > EXACT_FED_PER_BYTE.saturating_mul(len) {
                self.ready
                    .push_back(leaf(Span::new(self.pos, len), BlockKind::Unrendered));
                self.pos = len;
                return;
            }
            let end = if self.pos.saturating_add(width) >= len {
                len
            } else {
                next_line_start(self.src, self.pos + width)
            };
            let shadow = self.shadow(self.pos, end);
            self.exact_fed += shadow.text.len();
            #[cfg(test)]
            {
                self.parsed += shadow.text.len();
            }
            let roots = parse_shadow(&shadow);
            #[cfg(test)]
            self.record_view(&self.start_frontier(), end, &roots, shadow.text.len());
            let at_eof = end == len;
            let complete = if at_eof {
                roots.len()
            } else {
                roots.len().saturating_sub(1)
            };
            if complete == 0 && !at_eof {
                width = width.saturating_mul(2);
                continue;
            }
            let (first, grown) = self.first_settled(&roots, complete, end);
            if grown {
                self.ready
                    .push_back(leaf(Span::new(self.pos, len), BlockKind::Unrendered));
                self.pos = len;
                return;
            }
            #[cfg(test)]
            let (pos0, ready0) = (self.pos, self.ready.len());
            #[cfg(test)]
            let settled_upto = roots
                .get(complete)
                .map_or(len, |next| line_start(self.src, next.start));
            #[cfg(test)]
            self.check_exact_settle(first, settled_upto);
            match first {
                Some(problem) if self.apply(problem) => {
                    #[cfg(test)]
                    let limit = problem.at;
                    let line = line_start(self.src, problem.at);
                    let before = roots[..complete]
                        .partition_point(|root| line_start(self.src, root.start) < line);
                    let keep = before.saturating_sub(1);
                    if keep > 0 {
                        let upto = line_start(self.src, roots[keep].start);
                        self.commit(&roots[..keep], upto, false);
                    }
                    width = (2 * (next_line_start(self.src, problem.at) - self.pos)).max(1);
                    #[cfg(test)]
                    self.check_exact_commit("exact_keep", pos0, ready0, limit);
                }
                Some(_) => {
                    let shadow = self.shadow(self.pos, len);
                    self.exact_fed += shadow.text.len();
                    #[cfg(test)]
                    {
                        self.parsed += shadow.text.len();
                    }
                    let roots = parse_shadow(&shadow);
                    #[cfg(test)]
                    self.record_view(&self.start_frontier(), len, &roots, shadow.text.len());
                    self.commit(&roots, len, false);
                }
                None => {
                    let upto = roots
                        .get(complete)
                        .map_or(len, |next| line_start(self.src, next.start));
                    self.commit(&roots[..complete], upto, false);
                    width = width.saturating_mul(2);
                    #[cfg(test)]
                    self.check_exact_commit("exact_commit", pos0, ready0, settled_upto);
                }
            }
        }
    }

    #[cfg(test)]
    fn fill_sequentially(&mut self) {
        loop {
            let end = self.window_end();
            let shadow = self.shadow(self.pos, end);
            self.parsed += shadow.text.len();
            let roots = parse_shadow(&shadow);
            self.record_view(&self.start_frontier(), end, &roots, shadow.text.len());
            let at_eof = end == self.src.len();
            let complete = if at_eof {
                roots.len()
            } else {
                roots.len().saturating_sub(1)
            };
            if complete == 0 && !at_eof {
                self.window = self.window.saturating_mul(2);
                continue;
            }
            if let (Some(problem), _) = self.first_settled(&roots, complete, end)
                && self.apply(problem)
            {
                continue;
            }
            let upto = roots
                .get(complete)
                .map_or(self.src.len(), |next| line_start(self.src, next.start));
            self.commit(&roots[..complete], upto, false);
            return;
        }
    }

    #[cfg(test)]
    fn window_end(&self) -> usize {
        let target = self.pos.saturating_add(self.window);
        if target >= self.src.len() {
            self.src.len()
        } else {
            next_line_start(self.src, target)
        }
    }

    fn decide(&mut self, target: usize) -> Option<usize> {
        let len = self.src.len();
        let mut frontier = Frontier {
            at: self.pos,
            stack: Vec::new(),
            content: self.pos,
            top_level: true,
            paragraph_open: false,
        };
        let mut width = 0usize;
        let mut reach = self.pos;
        let mut last_fix = self.pos;
        #[cfg(test)]
        if self.laws.is_some() {
            let lines = self.full_leaf_lines();
            if let Some(laws) = self.laws.as_mut() {
                Self::note_successors(laws, &lines);
                laws.snapshots.push(lines);
            }
        }
        while frontier.at < len {
            let r = frontier.at;
            let two_lines = next_line_start(self.src, next_line_start(self.src, r));
            let end = if r.saturating_add(width) >= len {
                len
            } else {
                line_start(self.src, r + width).max(two_lines).max(reach)
            };
            let shadow = self.shadow(r, end);
            #[cfg(test)]
            if self.laws.is_some() {
                self.check_widths(&frontier);
            }
            let (mut text, _) = expand_tabs(self.synthetic(&frontier).as_bytes(), 0);
            let anchor = text.len();
            text.push_str(&shadow.text);
            #[cfg(test)]
            {
                self.parsed += text.len();
            }
            let mut roots = raw_tree(&text, 0);
            mark_synthetic(&mut roots, anchor);
            remap(&mut roots, &|p| {
                if p < anchor {
                    r
                } else {
                    shadow.src(p - anchor)
                }
            });
            let mut leaves = Vec::new();
            collect_leaves(&roots, &mut Vec::new(), &mut leaves);
            #[cfg(test)]
            self.record_view(&frontier, end, &roots, text.len());
            let at_eof = end == len;
            let settled = match leaves.last() {
                Some(last) if !at_eof => line_start(self.src, last.start),
                _ => len,
            };
            let audit = self.audit(&roots, roots.len(), r, end);
            let problem =
                audit.problems.iter().copied().filter(|p| {
                    p.at < settled || matches!(p.fix, Fix::Remove | Fix::Inert | Fix::Add)
                });
            #[cfg(test)]
            let problem = self.corrupt_choice(problem);
            #[cfg(not(test))]
            let problem = problem.min();
            #[cfg(test)]
            if self.laws.is_some() {
                self.check_choice(
                    r,
                    settled,
                    &audit.problems,
                    problem,
                    at_eof || !leaves.is_empty(),
                );
            }
            if let Some(problem) = problem {
                if problem.at < last_fix {
                    self.fired(Check::Monotone);
                    return None;
                }
                last_fix = problem.at;
                let containing = leaves.partition_point(|leaf| leaf.start <= problem.at);
                let candidate = match problem.fix {
                    Fix::Remove => containing.checked_sub(2),
                    _ => containing.checked_sub(1),
                };
                let restart = match candidate {
                    Some(i) => {
                        let found = self.restart_at(&roots, &leaves, i, &frontier);
                        #[cfg(test)]
                        self.record_restart(&frontier, end, i, found.as_ref());
                        let Some(found) = found else {
                            self.fired(Check::Restart);
                            return None;
                        };
                        found
                    }
                    None => frontier.clone(),
                };
                #[cfg(test)]
                let restart = if self.choose_last {
                    frontier.clone()
                } else {
                    restart
                };
                #[cfg(test)]
                let before = self
                    .laws
                    .is_some()
                    .then(|| (self.full_leaf_lines(), self.plain_leaf_lines()));
                #[cfg(test)]
                let reference_before = self.laws.is_some().then(|| self.reference_now());
                #[cfg(test)]
                let problem = self.corrupt_fix(problem);
                if !self.apply(problem) {
                    self.fired(Check::Apply);
                    return None;
                }
                if self.stuck.contains(&problem.at) {
                    self.fired(Check::Stuck);
                    return None;
                }
                #[cfg(test)]
                if let Some(before) = before {
                    self.observe_fix(restart.at, problem, &before);
                }
                #[cfg(test)]
                if let Some(reference_before) = reference_before {
                    let after = self.reference_now();
                    let pos = self.pos;
                    let mut points: Vec<usize> = reference_before
                        .iter()
                        .chain(&after)
                        .flat_map(|b| [b.span.start, b.span.end])
                        .chain(lines(self.src, 0, self.src.len()).map(|(line, _)| line))
                        .chain([pos])
                        .filter(|&b| b < line_start(self.src, problem.at))
                        .collect();
                    points.sort_unstable();
                    points.dedup();
                    let moved = points.into_iter().find(|&b| {
                        boundary_of(&after, b) != boundary_of(&reference_before, b)
                            || (boundary_of(&reference_before, b)
                                && segment(&after, 0, b) != segment(&reference_before, 0, b))
                    });
                    if boundary_of(&reference_before, pos)
                        && (!boundary_of(&after, pos)
                            || segment(&after, 0, pos) != segment(&reference_before, 0, pos))
                    {
                        self.law_failure(format!(
                            "locality: fix {problem:?} changed the reference before {pos}"
                        ));
                    }
                    if let Some(b) = moved {
                        self.law_failure(format!(
                            "locality_strict: fix {problem:?} changed the reference before {b}"
                        ));
                    }
                }
                #[cfg(test)]
                if self.laws.is_some() {
                    if !(r <= restart.at && restart.at <= problem.at) {
                        self.law_failure(format!(
                            "restart_fix: restart {} outside [{r}, {}]",
                            restart.at, problem.at
                        ));
                    }
                    let after = self.global_problems();
                    if let Some(q) = after.iter().find(|q| q.at < problem.at) {
                        self.law_failure(format!("monotone: fix {problem:?} left {q:?}"));
                    }
                }
                frontier = restart;
                if frontier.top_level && frontier.at >= target {
                    return Some(frontier.at);
                }
                width = (end - r) / 2;
                reach = 0;
                continue;
            }
            if at_eof {
                return Some(len);
            }
            if let Some(i) = leaves.len().checked_sub(1) {
                let found = self.restart_at(&roots, &leaves, i, &frontier);
                #[cfg(test)]
                self.record_restart(&frontier, end, i, found.as_ref());
                #[cfg(test)]
                if self.laws.is_some() {
                    match &found {
                        Some(next) if r <= next.at && next.at <= settled => {}
                        other => self.law_failure(format!(
                            "restart_adv: {:?} outside [{r}, {settled}]",
                            other.as_ref().map(|f| f.at)
                        )),
                    }
                }
                let Some(next) = found else {
                    self.fired(Check::Restart);
                    return None;
                };
                if next.at > r {
                    frontier = next;
                    if frontier.top_level && frontier.at >= target {
                        return Some(frontier.at);
                    }
                }
            }
            #[cfg(test)]
            if frontier.at == r && self.laws.is_some() {
                let lines = self.full_leaf_lines();
                let inside = lines.iter().filter(|&&l| r < l && l < end).count();
                if let Some(laws) = self.laws.as_mut() {
                    laws.stall_lines = laws.stall_lines.max(inside);
                }
            }
            width = (end - r).saturating_mul(2);
            reach = next_line_start(self.src, end);
        }
        Some(len)
    }

    fn restart_at(
        &self,
        roots: &[Raw],
        leaves: &[Leaf],
        i: usize,
        current: &Frontier,
    ) -> Option<Frontier> {
        #[cfg(test)]
        if self.refuse_restarts {
            return None;
        }
        let r = current.at;
        let leaf_line = line_start(self.src, leaves[i].start);
        if leaf_line <= r {
            return Some(current.clone());
        }
        let mut line = leaf_line;
        let mut hidden = None;
        let mut covering = None;
        while line > r {
            let previous = line_start(self.src, line - 1);
            let text = &self.src[previous..line];
            covering = i.checked_sub(1).filter(|&p| leaves[p].end > previous);
            if covering.is_some() || is_blank(text) || self.stops_at_markers(text) {
                break;
            }
            if !markers_only(text) {
                hidden = Some(previous);
            }
            line = previous;
        }
        let unanchored = line == r && covering.is_none() && current.paragraph_open;
        if line == leaf_line {
            return match covering.filter(|&p| leaves[p].paragraph) {
                Some(p) => self.frontier_at(roots, &leaves[p].path, line, current, true),
                None => self.frontier_at(roots, &leaves[i].path, line, current, false),
            };
        }
        match hidden {
            _ if unanchored => Some(current.clone()),
            None => self.frontier_at(roots, &leaves[i].path, leaf_line, current, false),
            Some(start) if start == r => Some(current.clone()),
            Some(start) => {
                let content = &self.src[start..content_end(self.src, start)];
                match content.find('[') {
                    Some(offset) if markers_only(&content[..offset]) => self.frontier_at(
                        roots,
                        &path_to(roots, start + offset),
                        start,
                        current,
                        false,
                    ),
                    _ => Some(current.clone()),
                }
            }
        }
    }

    #[cfg(test)]
    fn stops_at_markers(&self, line: &str) -> bool {
        self.old_restart_rule && markers_only(line)
    }

    #[cfg(not(test))]
    fn stops_at_markers(&self, _line: &str) -> bool {
        false
    }

    fn frontier_at(
        &self,
        roots: &[Raw],
        path: &[usize],
        line: usize,
        current: &Frontier,
        paragraph_open: bool,
    ) -> Option<Frontier> {
        let mut stack = Vec::new();
        let mut content = None;
        let mut nodes = roots;
        let mut inherited = 0;
        for &index in path {
            let node = nodes.get(index)?;
            let opened = line_start(self.src, node.start);
            let container = matches!(node.kind, RawKind::BlockQuote | RawKind::Item);
            if node.synthetic {
                if container {
                    let opener = *current.stack.get(inherited)?;
                    if opener.item != (node.kind == RawKind::Item) {
                        return None;
                    }
                    stack.push(opener);
                    inherited += 1;
                }
            } else if opened < line {
                if container {
                    stack.push(self.opener(node)?);
                }
            } else {
                if opened == line {
                    content = Some(skip_spaces(self.src, node.start));
                }
                break;
            }
            nodes = &node.children;
        }
        let content = match content {
            Some(content) => content,
            None if paragraph_open => line,
            None => line + self.src[line..content_end(self.src, line)].find('[')?,
        };
        let top_level = path.first().is_none_or(|&i| {
            roots
                .get(i)
                .is_some_and(|root| !root.synthetic && line_start(self.src, root.start) == line)
        });
        Some(Frontier {
            at: line,
            stack,
            content,
            top_level: top_level && !paragraph_open,
            paragraph_open,
        })
    }

    fn opener(&self, node: &Raw) -> Option<Opener> {
        let bytes = self.src.as_bytes();
        let item = node.kind == RawKind::Item;
        let marker_start = if item {
            skip_prefix(self.src, node.start)
        } else {
            skip_spaces(self.src, node.start)
        };

        let marker_end = if item {
            let mut j = marker_start;
            while bytes.get(j).is_some_and(u8::is_ascii_digit) {
                j += 1;
            }
            match bytes.get(j) {
                Some(b'.' | b')') if j > marker_start => j + 1,
                Some(b'-' | b'+' | b'*') if j == marker_start => j + 1,
                _ => return None,
            }
        } else if bytes.get(marker_start) == Some(&b'>') {
            marker_start + 1
        } else {
            return None;
        };
        Some(Opener {
            line: line_start(self.src, node.start),
            marker_start,
            marker_end,
            item,
        })
    }

    fn synthetic(&self, frontier: &Frontier) -> String {
        let src = self.src;
        let stack = &frontier.stack;
        let mut out = String::new();
        let mut i = 0;
        while i < stack.len() {
            let mut j = i;
            while j + 1 < stack.len() && stack[j + 1].line == stack[i].line {
                j += 1;
            }
            let opener = stack[j];
            out.push_str(&src[opener.line..opener.marker_end]);
            out.push_str(&self.tail(opener));
            out.push('\n');
            match stack.get(j + 1) {
                Some(next) => out.push_str(&src[next.line..next.marker_start]),
                None if frontier.paragraph_open => {
                    i = j + 1;
                    continue;
                }
                None => out.push_str(&src[frontier.at..frontier.content]),
            }
            out.push('\n');
            i = j + 1;
        }
        if stack.is_empty() && frontier.paragraph_open {
            out.push_str("z\n");
        }
        out
    }

    fn tail(&self, opener: Opener) -> String {
        if !opener.item {
            return " z".into();
        }
        let bytes = self.src.as_bytes();
        let mut column = 0;
        for &b in &bytes[opener.line..opener.marker_end] {
            column = if b == b'\t' {
                column / 4 * 4 + 4
            } else {
                column + 1
            };
        }
        let start = column;
        let mut j = opener.marker_end;
        while let Some(&b) = bytes.get(j).filter(|&&b| b == b' ' || b == b'\t') {
            column = if b == b'\t' {
                column / 4 * 4 + 4
            } else {
                column + 1
            };
            j += 1;
        }
        let blank = j >= content_end(self.src, opener.marker_end);
        if blank || column - start >= 5 {
            " z".into()
        } else {
            format!("{}z", &self.src[opener.marker_end..j])
        }
    }

    fn commit(&mut self, roots: &[Raw], upto: usize, exact: bool) {
        for root in roots {
            let start = line_start(self.src, root.start).max(self.pos);
            self.holes(self.pos, start);
            let last = root.end.saturating_sub(1).max(root.start);
            let end = next_line_start(self.src, last).max(start);
            let mut block = self.convert(root, 0, 0);
            block.span = Span::new(start, end);
            self.ready.push_back(block);
            self.pos = end;
        }
        let mut upto = upto;
        while !exact && upto > self.pos && upto < self.src.len() {
            let previous = line_start(self.src, upto - 1);
            if is_blank(&self.src[previous..upto]) {
                break;
            }
            upto = previous;
        }
        if upto > self.pos {
            self.holes(self.pos, upto);
            self.pos = upto;
        }
    }

    fn holes(&mut self, from: usize, to: usize) {
        let mut run: Option<Span> = None;
        for (line, next) in lines(self.src, from, to) {
            if is_blank(&self.src[line..next]) {
                if let Some(span) = run.take() {
                    self.ready.push_back(leaf(span, BlockKind::LinkDefinitions));
                }
            } else {
                run = Some(Span::new(run.map_or(line, |r| r.start), next));
            }
        }
        if let Some(span) = run {
            self.ready.push_back(leaf(span, BlockKind::LinkDefinitions));
        }
    }

    fn convert(&self, raw: &Raw, items: usize, quotes: usize) -> Block {
        let src = self.src;
        let span = Span::new(raw.start, raw.end);
        let children = |items, quotes| -> Vec<Block> {
            raw.children
                .iter()
                .map(|c| self.convert(c, items, quotes))
                .collect()
        };
        match raw.kind {
            RawKind::Paragraph => paragraph(src, raw.start, raw.start, raw.end, quotes, false),
            RawKind::Heading(level) => heading(src, raw, level, quotes),
            RawKind::BlockQuote => Block {
                children: children(items, quotes + 1),
                ..leaf(span, BlockKind::BlockQuote)
            },
            RawKind::List(ordered) => Block {
                children: children(items, quotes),
                ..leaf(span, BlockKind::List { ordered })
            },
            RawKind::Item => self.item(raw, items, quotes),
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
            RawKind::Html => match self.masks.get(&skip_spaces(src, raw.start)) {
                Some(mask) => {
                    let open = skip_spaces(src, raw.start);
                    let closed = mask.close;
                    let start = open + 2;
                    let end = closed.unwrap_or(raw.end).max(start);
                    let lines = raw
                        .lines
                        .iter()
                        .map(|&line| trim_eol(src, line))
                        .map(|line| {
                            Span::new(line.start.clamp(start, end), line.end.clamp(start, end))
                        })
                        .collect();
                    leaf(
                        span,
                        BlockKind::DisplayMath {
                            content: Content {
                                span: Span::new(start, end),
                                lines,
                            },
                            closed: closed.is_some(),
                        },
                    )
                }
                None => leaf(span, BlockKind::Html),
            },
            RawKind::Rule => leaf(span, BlockKind::ThematicBreak),
            RawKind::NestingLimit => leaf(span, BlockKind::NestingLimit),
        }
    }

    fn item(&self, raw: &Raw, items: usize, quotes: usize) -> Block {
        let src = self.src;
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
            .enumerate()
            .map(|(i, child)| match (i, task) {
                (0, Some(task)) => {
                    paragraph(src, child.start, task.checkbox.end, child.end, quotes, true)
                }
                _ => self.convert(child, items + 1, quotes),
            })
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
}

impl Iterator for BlockParser<'_> {
    type Item = Block;

    fn next(&mut self) -> Option<Block> {
        loop {
            if let Some(block) = self.ready.pop_front() {
                return Some(block);
            }
            if self.pos >= self.src.len() {
                return None;
            }
            self.fill();
        }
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

fn paragraph(
    src: &str,
    start: usize,
    text: usize,
    end: usize,
    quotes: usize,
    tokens: bool,
) -> Block {
    let last = end.saturating_sub(1).max(start);
    let span = Span::new(start, next_line_start(src, last).max(start));
    let text_end = content_end(src, last).max(text);
    Block {
        inlines: inline::scan(src, &segments(src, text, text_end, quotes), tokens),
        ..leaf(span, BlockKind::Paragraph)
    }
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
    Block {
        inlines: inline::scan(src, &lines, false),
        ..leaf(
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

#[cfg(test)]
pub(crate) const ABSORB_BOUND: usize = 4;

#[cfg(test)]
fn segment(blocks: &[Block], from: usize, to: usize) -> Vec<Block> {
    blocks
        .iter()
        .filter(|b| from <= b.span.start && b.span.start < to)
        .cloned()
        .collect()
}

#[cfg(test)]
fn boundary_of(blocks: &[Block], at: usize) -> bool {
    !blocks.iter().any(|b| b.span.start < at && at < b.span.end)
}

#[cfg(test)]
pub(crate) struct RestartCase {
    pub(crate) question: String,
    pub(crate) expected: String,
    pub(crate) failures: Vec<String>,
    pub(crate) any_leaf_line_changes: usize,
    pub(crate) line_fix_starts: usize,
}

#[cfg(test)]
fn spans_line(blocks: &[Block]) -> String {
    let mut out = format!("{}", blocks.len());
    for b in blocks {
        let defs = match b.kind {
            BlockKind::LinkDefinitions => 1,
            BlockKind::Unrendered => 2,
            _ => 0,
        };
        out.push_str(&format!(" {} {} {defs}", b.span.start, b.span.end));
    }
    out
}

#[cfg(test)]
pub(crate) fn restart_case(text: &str, window: usize) -> RestartCase {
    restart_case_with(text, window, |_| {})
}

#[cfg(test)]
pub(crate) fn restart_case_with(
    text: &str,
    window: usize,
    hook: impl Fn(&mut BlockParser),
) -> RestartCase {
    let mut parser = BlockParser::with_settings(text, 0, window, false);
    hook(&mut parser);
    parser.laws = Some(Laws::default());
    parser.tape = Some(Tape::default());
    let found: Vec<Block> = parser.by_ref().collect();
    let reference: Vec<Block> = BlockParser::with_settings(text, 0, usize::MAX, true).collect();
    let laws = parser.laws.take().unwrap_or_default();
    let tape = parser.tape.take().unwrap_or_default();
    let mut failures = laws.failures.clone();
    failures.extend(
        tape.conflicts
            .iter()
            .map(|c| format!("oracle is not a function: {c}")),
    );
    failures.extend(laws.widths.iter().map(|w| format!("H4: {w}")));
    let last = parser.reference_now();
    if parser.global_problems().is_empty() && last != segment(&last, 0, text.len()) {
        failures.push("ref_seg: the reference has a block past the end".into());
    }
    if found != reference {
        failures.push("output differs from sequential masking".into());
    }
    if parser.fallbacks() > 0 {
        failures.push(format!("phase_b: {} fallbacks", parser.fallbacks()));
    }

    if parser.stuck_hits() > 0 {
        failures.push(format!(
            "{} positions reached the fix cap",
            parser.stuck_hits()
        ));
    }
    if laws.below_changed > 0 {
        failures.push(format!(
            "V: {} fixes changed an earlier start line of a leaf that is not an empty container",
            laws.below_changed
        ));
    }
    if laws.near > 0 {
        failures.push(format!(
            "AR: {} leaf lines between a restart line and its site",
            laws.near
        ));
    }
    if let Some((line, sites)) = laws.site_lines.iter().find(|(_, sites)| sites.len() > 1) {
        failures.push(format!("SL: line {line} has fix sites {sites:?}"));
    }
    if laws.backward > 0 {
        failures.push(format!("monotone: {} fixes went backwards", laws.backward));
    }
    if laws.first_not_add > 0 {
        failures.push(format!("first fix not an Add {} times", laws.first_not_add));
    }
    for y in 0..text.len() {
        let mut next: Vec<Option<usize>> = laws
            .snapshots
            .iter()
            .map(|lines| lines.iter().copied().find(|&a| a > y))
            .collect();
        next.sort_unstable();
        next.dedup();
        if next.len() > ABSORB_BOUND + 1 {
            failures.push(format!("A': byte {y} saw next leaf starts {next:?}"));
            break;
        }
    }
    let bytes = text.as_bytes();
    let starts: Vec<usize> = std::iter::once(0)
        .chain(
            (0..bytes.len())
                .filter(|&i| {
                    bytes[i] == b'\n' || (bytes[i] == b'\r' && bytes.get(i + 1) != Some(&b'\n'))
                })
                .map(|i| i + 1),
        )
        .collect();
    let blanks: Vec<usize> = starts
        .iter()
        .copied()
        .filter(|&l| l < text.len() && is_blank(&text[l..next_line_start(text, l)]))
        .collect();
    let skips: Vec<(usize, usize)> = (0..=text.len())
        .map(|p| (p, skip_spaces(text, p)))
        .filter(|&(p, q)| p != q)
        .collect();
    let mut probe = BlockParser::with_settings(text, 0, usize::MAX, true);
    let openings: Vec<(usize, Mask)> = (0..text.len())
        .filter(|&p| text.is_char_boundary(p))
        .filter_map(|p| probe.opening(p).map(|m| (p, m)))
        .collect();
    let mut q = format!("R {} {window} {}", text.len(), starts.len());
    for l in &starts {
        q.push_str(&format!(" {l}"));
    }
    q.push_str(&format!(" {}", blanks.len()));
    for l in &blanks {
        q.push_str(&format!(" {l}"));
    }
    q.push_str(&format!(" {}", skips.len()));
    for (p, k) in &skips {
        q.push_str(&format!(" {p} {k}"));
    }
    q.push_str(&format!(" {}", openings.len()));
    for (p, m) in &openings {
        q.push_str(&format!(
            " {p} {} {} {}",
            u8::from(m.close.is_some()),
            m.close.unwrap_or(0),
            m.end
        ));
    }
    q.push_str(&format!(" {}", tape.views.len()));
    for (k, v) in &tape.views {
        q.push_str(&format!(" {k} {v}"));
    }
    q.push_str(&format!(" {}", tape.restarts.len()));
    for (k, v) in &tape.restarts {
        q.push_str(&format!(" {k} {v}"));
    }
    q.push_str(&format!(" {}", tape.verifies.len()));
    for (k, v) in &tape.verifies {
        q.push_str(&format!(" {k} {v}"));
    }
    RestartCase {
        question: q,
        expected: format!(
            "out {} fed {} fallbacks {}",
            spans_line(&found),
            parser.parsed_bytes(),
            parser.fallbacks()
        ),
        failures,
        any_leaf_line_changes: laws.below_changed_any_leaf,
        line_fix_starts: laws.line_fix_starts,
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use proptest::prelude::*;

    use super::{
        BlockParser, Check, EXACT_FED_PER_BYTE, Fix, Laws, MAX_FIXES_PER_OPENER, Problem,
        expand_tabs, parse_shadow,
    };
    use crate::lines::next_line_start;

    pub(crate) const FRAGMENTS: &[&str] = &[
        "$$",
        "$$",
        "$",
        "\\",
        "`",
        "```",
        "~~~",
        "---",
        "- ",
        "- [ ] ",
        "1. ",
        "2) ",
        "> ",
        ">",
        "<?",
        "?>",
        "?",
        "<div>",
        "[a]: /u",
        "\"t\"",
        "#",
        "# ",
        "a",
        "b c",
        "    ",
        "\t",
        " ",
        "\n",
        "\n",
        "\n",
        "\n\n",
        "\r\n",
        "\r",
        "é",
        "> $$",
        "- $$",
        "  $$",
        "$$ x $$",
        "$$\n",
        "===",
        "- - $$",
        "> - $$",
        "- > $$",
        "1. $$",
        "   ",
        "[b]:\n",
        "[b]:\n/u\n",
        "[b]: /u\n\"t\"\n",
        "[b]:\n/u\n'multi\nline'\n",
        "[b\nc]: /u\n",
        "1.\n",
        "-\n",
        "*\n",
        "    >\n",
        "    $$\n",
        "===\n",
        "---\n",
        "lazy\n",
        "> a\nlazy\n",
        "- a\nlazy\n",
        "<script>",
        "</script>",
        "<pre>",
        "</pre>",
        "<style>",
        "</style>",
        "<textarea>",
        "</textarea>",
        "<!--",
        "-->",
        "<![CDATA[",
        "]]>",
        "<!X",
        "</div>",
        "<table>",
        "<a href=\"x\">",
        "<x-y>",
        "````",
        "~~~~",
        "``` x\n",
        "-\t",
        "10) ",
        "* ",
        "    - ",
        "  > ",
    ];

    pub(crate) const PREFIXES: &[&str] = &[
        "", "", "- ", "> ", "1. ", "  ", "   ", "    ", "- - ", "> - ", "- > ", "> > ", ">", "\t",
        "-\t", "10) ", "* ", "+ ", "  > ", ">     ", "      ",
    ];

    pub(crate) const BODIES: &[&str] = &[
        "$$",
        "$$",
        "$$",
        "x",
        "$$ x",
        "x $$",
        "===",
        "---",
        "",
        "```",
        "~~~",
        "- x",
        "> x",
        "<div>",
        "[a]: /u",
        "$$ $$",
        "?>",
        "# h",
        "[b]:",
        "[b]:",
        "[b]: /u",
        "/u",
        "\"t\"",
        "'multi",
        "line'",
        "(t)",
        "[b",
        "c]: /u",
        "1.",
        "-",
        "*",
        ">",
        "    $$",
        "    >",
        "</div>",
        "<pre>",
        "</pre>",
        "<script>",
        "</script>",
        "<!--",
        "-->",
        "<?",
        "<![CDATA[",
        "]]>",
        "<!X",
        "<x-y>",
        "````",
        "lazy",
    ];

    const FLAT_FED_PER_BYTE: usize = 12;

    const EXACT_WORK_PER_BYTE: usize = 16;

    const PARSES_PER_LINE: usize = 3;

    const FLAT_DEPTH: usize = 6;

    fn sequential(text: &str) -> Vec<crate::Block> {
        let mut parser = BlockParser::with_settings(text, 0, usize::MAX, true);
        let blocks = parser.by_ref().collect();
        assert_eq!(parser.grown, 0, "a shrunk mask grew on {text:?}");
        blocks
    }

    fn restarting(text: &str, window: usize) -> (Vec<crate::Block>, usize, usize) {
        let mut parser = BlockParser::with_settings(text, 0, window, false);
        let blocks: Vec<crate::Block> = parser.by_ref().collect();
        assert_eq!(parser.stuck_hits(), 0, "{text:?} window {window}");
        (blocks, parser.parsed_bytes(), parser.fallbacks())
    }

    fn blocks(text: &str, window: usize) -> Vec<crate::Block> {
        restarting(text, window).0
    }

    fn container_mix() -> impl Strategy<Value = String> {
        prop::collection::vec(
            (prop::sample::select(PREFIXES), prop::sample::select(BODIES)),
            1..24,
        )
        .prop_map(|lines| {
            lines
                .iter()
                .map(|(prefix, body)| format!("{prefix}{body}\n"))
                .collect()
        })
    }

    proptest! {
        #![proptest_config(ProptestConfig { cases: 3000, failure_persistence: None, ..ProptestConfig::default() })]

        #[test]
        fn window_size_does_not_change_the_result(
            parts in prop::collection::vec(prop::sample::select(FRAGMENTS), 0..60),
            window in 1usize..48,
        ) {
            let text = parts.concat();
            prop_assert_eq!(blocks(&text, window), blocks(&text, usize::MAX));
        }

        #[test]
        fn restarting_matches_sequential_masking(
            parts in prop::collection::vec(prop::sample::select(FRAGMENTS), 0..60),
            window in 1usize..48,
        ) {
            let text = parts.concat();
            let (found, _, fallbacks) = restarting(&text, window);
            prop_assert_eq!(found, sequential(&text));
            prop_assert_eq!(fallbacks, 0);
        }

        #[test]
        fn restarting_matches_sequential_masking_on_container_mixes(
            text in container_mix(),
            window in 1usize..64,
        ) {
            let (found, _, fallbacks) = restarting(&text, window);
            prop_assert_eq!(found, sequential(&text));
            prop_assert_eq!(fallbacks, 0);
        }

        #[test]
        fn exact_reparsing_alone_matches_sequential_masking_in_bounded_work(
            parts in prop::collection::vec(prop::sample::select(FRAGMENTS), 1..60),
            mix in container_mix(),
            window in 1usize..64,
        ) {
            for text in [parts.concat(), mix] {
                let (found, parser) = hooked(&text, window, |p| p.refuse_restarts());
                prop_assert_eq!(&found, &sequential(&text), "{:?} window {}", text, window);
                prop_assert!(
                    parser.exact_fed <= EXACT_WORK_PER_BYTE * text.len(),
                    "{:?} window {}: fed {}",
                    text,
                    window,
                    parser.exact_fed
                );
            }
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig { cases: 200, failure_persistence: None, ..ProptestConfig::default() })]

        #[test]
        fn dense_container_mixes_feed_a_bounded_multiple_of_the_input(
            unit in container_mix(),
            repeat in 50usize..400,
        ) {
            let text = unit.repeat(repeat);
            let (_, fed, fallbacks) = restarting(&text, 16 * 1024);
            prop_assert_eq!(fallbacks, 0);
            prop_assert!(container_depth(&text) <= FLAT_DEPTH);
            prop_assert!(
                fed <= FLAT_FED_PER_BYTE * text.len(),
                "fed {} bytes for {} bytes of {:?}",
                fed,
                text.len(),
                unit
            );
        }
    }

    pub(crate) const DENSE_MATH: &[&str] = &[
        "- $$\n  x = 1\n  $$\n",
        "> $$\n> x = 1\n> $$\n>\n",
        "> $$\n",
        "$$\nx = 1\n$$\n",
        "$$\n",
        "- $$\n",
        "- $$\n\n",
        "1. $$\n   x\n",
        "- - $$\n",
        "- > $$\n",
        "> - $$\n",
        "> $$\nx\n",
        "> $$\n- x\n",
        "$$\n===\n",
        "- [a]: /u\n      $$\n",
        "> [a]: /u\n>     $$\n- [a]: /u\n      $$\n",
        "> a\n- [a]: /u\n      $$\n",
        "- a\n> [a]: /u\n>     $$\n",
    ];

    #[test]
    fn dense_display_math_parses_in_linear_work() {
        for unit in DENSE_MATH {
            let mut per_byte = Vec::new();
            for count in [1000, 8000] {
                let text = unit.repeat(count);
                let (found, fed, fallbacks) = restarting(&text, 16 * 1024);
                assert!(!found.is_empty());
                assert!(container_depth(&text) <= FLAT_DEPTH, "{unit:?}");
                assert_eq!(fallbacks, 0, "{unit:?} x{count}");
                assert!(
                    (text.len()..=FLAT_FED_PER_BYTE * text.len()).contains(&fed),
                    "{unit:?} x{count}: fed {fed} bytes to pulldown-cmark for {} bytes of input",
                    text.len()
                );
                per_byte.push(fed as f64 / text.len() as f64);
                println!(
                    "{unit:?} x{count}: {:.2} bytes fed per input byte",
                    fed as f64 / text.len() as f64
                );
            }
            assert!(
                per_byte[1] <= per_byte[0] * 1.25 + 0.5,
                "{unit:?}: bytes fed per input byte grew from {:.2} to {:.2}",
                per_byte[0],
                per_byte[1]
            );
        }
    }

    #[test]
    fn restarts_match_sequential_masking_on_dense_shapes() {
        for unit in DENSE_MATH {
            let text = unit.repeat(40);
            for window in [1, 64, usize::MAX] {
                let (found, _, fallbacks) = restarting(&text, window);
                assert_eq!(found, sequential(&text), "{unit:?} window {window}");
                assert_eq!(fallbacks, 0, "{unit:?} window {window}");
            }
        }
    }

    pub(crate) const REGRESSIONS: &[(&str, usize)] = &[
        ("- > <div>\r\n  $$\n>[a]: /u\n$$\n10) $$\n", 1),
        (
            "\r*\n> [b]:\n/u\n$$[a]: /u\n\n> a\nlazy\n1.\n\n<textarea>``` x\na- [ ] <!--",
            2,
        ),
        (
            "$$\n`- - $$\r\n[a]: /u---\\$\r\n\"t\"\r\n<div>$    ---\r\"t\"- [ ] 2) <?- $$\r\"t\"$\n\n\n`- [ ] \r\n2) \n> \n1. $$> $$---[a]: /u$$\\  $$- > $$\té#$",
            10,
        ),
        (
            "[a]: /u \r$$\n- - $$>- $$#    `\\\n\n[a]: /u\n\"t\"\n    - - > $$\"t\"> - $$1. # $$ x $$$$1. éa```\n\n- [ ] ~~~a   \n- [ ] $$a~~~- - > $$$\"t\"$$\n- > $$[a]: /u- ~~~\"t\"$$`?",
            44,
        ),
        (
            "\\é`\t<div>\n2) - $$<?- - $$- - [ ] - - $$$$ x $$> \n- > $$\\b c?> - $$~~~> $$\n$$\n    \t> - $$\"t\"[a]: /u===1. <??\n\n\r\n- [ ] <?\n>~~~?   > $$1. $$> - $$\\   > - $$?<?\n\n$\n\n$<div>\\",
            12,
        ),
        (
            "$$ x $$\\$$ x $$        \n===    \n\n1. \"t\"   é# \n    \n>\t- > $$1. > $$\n>     #> $$\n?> ``` $$ x $$$$# - [ ] 1. $$---",
            17,
        ),
        (
            "#===# a\n\n2) \n$$  $$$$ x $$> $$\n  $$    \t> $$$\n> $$\n?- \n\n\t- > $$\"t\"$$ x $$é\r>#-\t> > - $$    \t> \n\n2) >\r    \t> - $$`\n\n>\t",
            usize::MAX,
        ),
    ];

    #[test]
    fn restarts_found_by_long_random_runs_match_sequential_masking() {
        for &(text, window) in REGRESSIONS {
            let (found, _, fallbacks) = restarting(text, window);
            assert_eq!(found, sequential(text), "{text:?}");
            assert_eq!(fallbacks, 0, "{text:?}");
        }
    }

    pub(crate) const DEFINITION_REGRESSIONS: &[(&str, usize)] = &[
        ("[b]:\n    >\n    $$", usize::MAX),
        ("> [b]:\n> 1.\n>     $$", 1),
        ("[b]:\n1.\n    $$", usize::MAX),
        ("\n[b]:\n1. \n- \nu", 2),
        ("[b]:\n1.\n    $$", 1),
        ("[b]:\n1.\n    ]>\r\r\n", 5),
        ("[b]:\n    >\r0)\n> - <!X\r\n", 1),
        ("[b]:\n    >\n    $$", 100),
        ("10)\n    2)\n[b]:\r\n    >\n1.\n\n", 5),
        ("[b]:\n1.\n    $$", 5),
        ("[b]:\n    -\n\t$$", usize::MAX),
        (">[b]:\n>1.\r    $$", 16384),
        ("[b]:\n*\n    $$", 8),
        ("[b]:\n*\n    $$", 16384),
        ("[b]:\r1.\n<x-y>\n->\n", 1),
        ("[b]:\n    >\n </pre>\n1.\n\n", 3),
        ("[b]:\n\t-\n    $$", 1),
        ("[b]:\n    -\n    $$", 1),
        ("[b]:\n1.\r0)  ===\n\n", 1),
        ("[b]:\n    >\n    >\r > 1.\n", 2),
        ("\"\n\n >\r\n[b]:\n1.\n-\n\n", 8),
        ("[b]:\n      >\n0)\rpre>\t<div>\n", 13),
        ("[b]:\r1.\n    y\n``\n", 1),
        ("[b]:\n*\n\t$$", 16384),
        ("[b]:\n    >\n    --\n ?>\r\n", 5),
        ("[b]:\n    >\n    $$", 8),
        ("[b]:\n1.\r    $$", 3),
        ("[b]:\n\t>\n    $$", 3),
        ("\n\t---```\n[b]:\n1.\n[\nc]:$", 13),
        ("[b]:\n1.\n[\nc]:A[$$", 3),
        ("- lazy\n\r[b]:\n1.\n[b]:==\n[b\nc]: /u\n", 3),
        ("[b]:\n1.\n - \n<?```", 5),
        ("]:\n-\n[b]:\n\t-\n    y\nipt>===", 13),
        ("[b]:\n1.\n[b]:a\ni\n>", 8),
        (
            ": <a b>\n- > <style>> a\nlazy\n-\n[b]:\n \t1.\n\t`\n - ]  )````\n",
            40,
        ),
        ("[b]:\n    -\n<a f=\"x\">\n \t", 2),
        ("[b]:\n1.\n*\t\n\t<x-y>", 8),
        ("[b]:\n*\n[b]:\n$$x", 3),
        ("[c]:\n1.\n     /u\n\t", 5),
        ("[b]:\n1.\n    re>\rb", 2),
        ("[b]:\n1.\n    -\n<?\n", 1),
        ("\n[b]:\n1.\n[\nc]:é", 3),
        ("[b]:\n1.\n[b]:\n=~~\n", 3),
        ("[b]:\n    -\n\ty\na>)<!Xa \t", 1),
        ("[b]:\n1.\n    y\ne'\n", 8),
        ("[b\ncb]:\n1.\n[b]:\nl", 5),
        ("[b]:\n1.\n\tlazy\n-\t\t", 1),
        ("[b]:\n1.\n\t$$", 5),
        ("[b]:\n1.\n  1.\n```)", 8),
        ("[b]:\n1.\r2)\n x10) ", 3),
        ("-\n[b]:\n    -\n2)\n=", 13),
        ("[b]:\n1.\n[b]:>\r<styl~~~a\n===\n>", 3),
        ("\n<!X</a>\n[b]:\n1.\n-\n\n", 2),
        ("~- > a\n\n[b]:\n1.\n[b]:\n/u\n $- - -\n)", 3),
        ("\n\n[b]:\n1.\n<a b>\n\n", 3),
    ];

    #[test]
    fn lines_inside_a_definition_are_never_restart_points() {
        for &(text, found_at) in DEFINITION_REGRESSIONS {
            for window in (1..text.len() + 2).chain([found_at, 16 * 1024, usize::MAX]) {
                let (found, _, fallbacks) = restarting(text, window);
                assert_eq!(found, sequential(text), "{text:?} window {window}");
                assert_eq!(fallbacks, 0, "{text:?} window {window}");
            }
            let case = super::restart_case(text, found_at);
            assert!(case.failures.is_empty(), "{text:?}: {:?}", case.failures);
        }
    }

    #[test]
    fn a_definition_near_a_window_edge_parses_like_sequential_masking() {
        for tail in [
            "[b]:\n1.\n    $$\n",
            "\n[b]:\n1. \n- \nu\n",
            "[b]:\n    >\n    $$\n",
        ] {
            for pad in (0..300).step_by(7) {
                let text = format!("{}{}\n\n{tail}", "a\n\n".repeat(5400), "b".repeat(pad));
                assert_eq!(
                    crate::parse(&text).blocks(),
                    sequential(&text),
                    "{tail:?} after {pad} padding bytes"
                );
            }
        }
    }

    #[test]
    fn a_fix_changes_nothing_before_its_own_line() {
        for text in [
            "a\n$$\n",
            "> a\n> $$\n",
            "- a\n  $$\n",
            "a\n$$\nx\n$$\n",
            "> a\n> $$\n> x\n> $$\n",
            "- a\n  $$\n  x\n  $$\n",
            "$$\na\n$$\n",
            "a\n\n$$\nb\n",
            "  > [b]: /u\r\n$$\n",
        ] {
            for window in [1, 2, 5, 64, usize::MAX] {
                let case = super::restart_case(text, window);
                assert!(
                    case.failures.is_empty(),
                    "{text:?} window {window}: {:?}",
                    case.failures
                );
            }
        }
    }

    #[test]
    fn a_fill_can_start_before_the_fixes_on_its_line() {
        let mut found = Vec::new();
        let texts = DENSE_MATH
            .iter()
            .map(|u| u.repeat(3))
            .chain(DEFINITION_REGRESSIONS.iter().map(|&(t, _)| t.to_owned()))
            .chain(REGRESSIONS.iter().map(|&(t, _)| t.to_owned()));
        for text in texts {
            for window in [1, 2] {
                let case = super::restart_case(&text, window);
                assert!(
                    case.failures.is_empty(),
                    "{text:?} window {window}: {:?}",
                    case.failures
                );
                if case.line_fix_starts > 0 {
                    found.push((text.clone(), window));
                }
            }
        }
        assert!(!found.is_empty());
        println!(
            "{} traces start a fill before the fixes on its line, e.g. {:?}",
            found.len(),
            found[0]
        );
    }

    #[test]
    fn v_counts_only_leaves_that_are_not_empty_containers() {
        let text = "  > [b]: /u\r\n$$\n";
        for window in [1, 2, 5, 64, usize::MAX] {
            let case = super::restart_case(text, window);
            assert!(case.any_leaf_line_changes > 0, "window {window}");
            assert!(
                case.failures.is_empty(),
                "window {window}: {:?}",
                case.failures
            );
            assert_eq!(blocks(text, window), sequential(text));
        }
    }

    pub(crate) fn definition_shape(items: usize) -> String {
        format!("[b]:\n1.\n    $$\n\n{}", "- $$\n".repeat(items))
    }

    fn hooked(
        text: &str,
        window: usize,
        set: impl Fn(&mut BlockParser),
    ) -> (Vec<crate::Block>, BlockParser<'_>) {
        let mut parser = BlockParser::with_settings(text, 0, window, false);
        set(&mut parser);
        let blocks: Vec<crate::Block> = parser.by_ref().collect();
        (blocks, parser)
    }

    fn check_corpus() -> Vec<String> {
        let mut texts: Vec<String> = DENSE_MATH.iter().map(|u| u.repeat(12)).collect();
        texts.push(definition_shape(8));
        texts.extend(DEFINITION_REGRESSIONS.iter().map(|&(t, _)| t.to_owned()));
        texts.extend(REGRESSIONS.iter().map(|&(t, _)| t.to_owned()));
        texts
    }

    fn fires_and_stays_exact(check: Check, texts: &[String], set: impl Fn(&mut BlockParser)) {
        let mut fired = 0;
        for text in texts {
            for window in [1, 2, 7, 64, 16 * 1024, usize::MAX] {
                let (found, parser) = hooked(text, window, &set);
                assert_eq!(found, sequential(text), "{text:?} window {window}");
                let here = parser.checks[check as usize];
                assert!(
                    here == 0 || parser.fallbacks() > 0,
                    "{text:?} window {window}"
                );
                fired += here;
            }
        }
        assert!(fired > 0, "the check never fired");
    }

    #[test]
    fn a_problem_before_the_last_fix_sends_the_window_to_exact_reparsing() {
        fires_and_stays_exact(Check::Monotone, &check_corpus(), |p| p.choose_last = true);
    }

    #[test]
    fn a_restart_that_cannot_be_built_sends_the_window_to_exact_reparsing() {
        fires_and_stays_exact(Check::Restart, &check_corpus(), |p| {
            p.refuse_restarts = true
        });
    }

    #[test]
    fn a_fix_that_does_not_apply_sends_the_window_to_exact_reparsing() {
        fires_and_stays_exact(Check::Apply, &check_corpus(), |p| p.flip_fix = true);
    }

    #[test]
    fn a_problem_left_in_phase_b_sends_the_window_to_exact_reparsing() {
        fires_and_stays_exact(Check::Audit, &check_corpus(), |p| p.old_restart_rule = true);
    }

    #[test]
    fn a_boundary_after_definition_text_sends_the_window_to_exact_reparsing() {
        let texts: Vec<String> = ["[b]:\n1.\n    $$\n", "\n[b]:\n1. \n- \nu\n"]
            .iter()
            .flat_map(|tail| {
                (0..40)
                    .map(move |pad| format!("{}{}\n\n{tail}", "a\n\n".repeat(30), "b".repeat(pad)))
            })
            .collect();
        fires_and_stays_exact(Check::Boundary, &texts, |p| p.old_restart_rule = true);
    }

    #[test]
    fn an_inert_mark_that_does_not_hold_sends_the_window_to_exact_reparsing() {
        fires_and_stays_exact(Check::Inert, &check_corpus(), |p| p.fake_inert = true);
    }

    #[test]
    fn inert_marks_after_definitions_are_probed_on_the_fast_path() {
        for unit in &DENSE_MATH[DENSE_MATH.len() - 4..] {
            let text = unit.repeat(40);
            let (found, parser) = hooked(&text, 16 * 1024, |_| {});
            assert_eq!(found, sequential(&text), "{unit:?}");
            assert!(parser.probes > 0, "{unit:?}");
            assert!(!parser.inert.is_empty(), "{unit:?}");
            assert_eq!(parser.fallbacks(), 0, "{unit:?}");
        }
    }

    pub(crate) fn capped_staircase(lines: usize) -> String {
        let mut text = String::from("a\n\n");
        for k in 0..31 {
            text.push_str(&format!("{}- a\n", "  ".repeat(k)));
        }
        for _ in 0..lines {
            text.push_str(&format!("{}- $$\n", "  ".repeat(31)));
        }
        text
    }

    #[test]
    fn a_capped_position_sends_its_root_to_exact_reparsing() {
        let text = capped_staircase(8);
        let (found, parser) = hooked(&text, 16 * 1024, |_| {});
        assert_eq!(found, sequential(&text));
        assert!(parser.checks[Check::Stuck as usize] > 0);
        assert!(parser.fallbacks() > 0);
        assert!(found.iter().all(|b| b.kind != crate::BlockKind::Unrendered));
    }

    #[test]
    fn exact_reparsing_past_its_budget_leaves_the_rest_unrendered() {
        let text = capped_staircase(16);
        let (found, parser) = hooked(&text, 16 * 1024, |_| {});
        let head = sequential("a\n\n");
        assert_eq!(found[..head.len()], head[..]);
        assert_eq!(found.len(), head.len() + 1);
        let last = &found[head.len()];
        assert_eq!(last.kind, crate::BlockKind::Unrendered);
        assert_eq!(last.span, crate::Span::new(3, text.len()));
        assert!(parser.exact_fed > EXACT_FED_PER_BYTE * text.len());
        assert!(parser.exact_fed <= (EXACT_FED_PER_BYTE + 4) * text.len());
    }

    #[test]
    fn exact_reparsing_alone_on_math_blocks_without_blank_lines_runs_out_of_budget() {
        let text = "$$\nx = 1\n$$\n".repeat(2000);
        let (found, parser) = hooked(&text, 1, |p| p.refuse_restarts());
        let (last, head) = found.split_last().expect("the note has blocks");
        assert_eq!(last.kind, crate::BlockKind::Unrendered);
        assert_eq!(last.span.end, text.len());
        assert!(head.len() < 2000);
        assert!(exact_or_unrendered(&found, &sequential(&text)));
        assert!(parser.exact_fed > EXACT_FED_PER_BYTE * text.len());
        assert!(parser.exact_fed <= (EXACT_FED_PER_BYTE + 4) * text.len());
    }

    fn exact_or_unrendered(found: &[crate::Block], reference: &[crate::Block]) -> bool {
        match found.split_last() {
            Some((last, head)) if last.kind == crate::BlockKind::Unrendered => {
                let at = last.span.start;
                head.len() <= reference.len()
                    && head == &reference[..head.len()]
                    && reference[head.len()..].iter().all(|b| b.span.start >= at)
                    && last.span.end == reference.last().map_or(at, |b| b.span.end.max(at))
            }
            _ => found == reference,
        }
    }

    #[test]
    fn a_shrunk_mask_whose_block_grows_leaves_the_rest_unrendered() {
        let mut grown = 0;
        let mut unrendered = 0;
        for text in check_corpus() {
            for window in [1, 7, 64, 16 * 1024, usize::MAX] {
                let (found, parser) = hooked(&text, window, |p| p.shrink_short = true);
                assert!(
                    exact_or_unrendered(&found, &sequential(&text)),
                    "{text:?} window {window}: {found:?}"
                );
                grown += parser.checks[Check::Grown as usize];
                unrendered +=
                    usize::from(found.iter().any(|b| b.kind == crate::BlockKind::Unrendered));
            }
        }
        assert!(grown > 0);
        assert!(unrendered > 0);
    }

    #[test]
    fn the_old_restart_rule_never_reaches_the_output() {
        for &(text, found_at) in DEFINITION_REGRESSIONS {
            for window in (1..text.len() + 2).chain([found_at, 16 * 1024, usize::MAX]) {
                let (found, _) = hooked(text, window, |p| p.old_restart_rule = true);
                assert_eq!(found, sequential(text), "{text:?} window {window}");
            }
        }
    }

    #[test]
    fn a_definition_before_a_long_list_stays_on_the_fast_path_in_linear_work() {
        let mut per_byte = Vec::new();
        for items in [1000, 4000, 16000] {
            let text = definition_shape(items);
            let (found, fed, fallbacks) = restarting(&text, 16 * 1024);
            assert_eq!(fallbacks, 0, "{items} items");
            if items <= 1000 {
                assert_eq!(found, sequential(&text));
            }
            per_byte.push(fed as f64 / text.len() as f64);
            assert!(
                fed <= FLAT_FED_PER_BYTE * text.len(),
                "{items} items: fed {fed}"
            );
        }
        assert!(
            per_byte[2] <= per_byte[0] * 1.25 + 0.5,
            "bytes fed per input byte grew: {per_byte:?}"
        );
    }

    struct Seeded(u64);

    impl Seeded {
        fn below(&mut self, n: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 % n as u64) as usize
        }
    }

    pub(crate) fn hunt_document(rng: &mut impl FnMut(usize) -> usize, lines: bool) -> String {
        let mut text = String::new();
        if lines {
            for _ in 0..1 + rng(14) {
                text.push_str(PREFIXES[rng(PREFIXES.len())]);
                text.push_str(BODIES[rng(BODIES.len())]);
                text.push_str(["\n", "\n", "\n", "\r\n", "\n\n"][rng(5)]);
            }
        } else {
            for _ in 0..1 + rng(80) {
                text.push_str(FRAGMENTS[rng(FRAGMENTS.len())]);
            }
        }
        text
    }

    fn view_and_audit(
        parser: &mut BlockParser,
        pos: usize,
        end: usize,
    ) -> (String, Vec<Problem>, Option<Problem>) {
        parser.pos = pos;
        let shadow = parser.shadow(pos, end);
        let roots = parse_shadow(&shadow);
        let complete = roots.len().saturating_sub(1);
        let audit = parser.audit(&roots, complete, pos, end);
        (shadow.text, audit.problems, audit.boundary)
    }

    #[test]
    fn marks_before_a_position_matter_only_through_the_last_mask_before_it() {
        let mut rng = Seeded(0x5eed_10ca1);
        let mut sensitive = 0;
        for round in 0..3000 {
            let text = hunt_document(&mut |n| rng.below(n), round % 2 == 0);
            let mut reference = BlockParser::with_settings(&text, 0, usize::MAX, true);
            reference.by_ref().for_each(drop);
            let starts: Vec<usize> = std::iter::once(0)
                .chain(text.match_indices('\n').map(|(i, _)| i + 1))
                .filter(|&i| i < text.len())
                .collect();
            let pos = starts[rng.below(starts.len())];
            let end = if rng.below(2) == 0 {
                text.len()
            } else {
                next_line_start(&text, pos + 1 + rng.below(text.len() - pos))
            };
            let last = reference.masks.range(..pos).next_back().map(|(&k, _)| k);
            let mut other = BlockParser::with_settings(&text, 0, usize::MAX, true);
            other.masks = reference.masks.clone();
            other.inert = reference.inert.clone();
            other.stuck = reference.stuck.clone();
            other.fixes = reference.fixes.clone();
            let below: Vec<usize> = other
                .masks
                .range(..last.unwrap_or(0))
                .map(|(&k, _)| k)
                .collect();
            for k in below {
                if rng.below(2) == 0 {
                    other.masks.remove(&k);
                }
            }
            for &at in starts.iter().filter(|&&at| at < pos) {
                match rng.below(4) {
                    0 => {
                        other.inert.insert(at);
                    }
                    1 => {
                        other.stuck.insert(at);
                    }
                    2 => {
                        other.fixes.insert(at, MAX_FIXES_PER_OPENER);
                    }
                    _ => {
                        other.inert.remove(&at);
                        other.stuck.remove(&at);
                        other.fixes.remove(&at);
                    }
                }
            }
            let expected = view_and_audit(&mut reference, pos, end);
            assert_eq!(
                view_and_audit(&mut other, pos, end),
                expected,
                "{text:?} at {pos}..{end}"
            );
            if let Some(k) = last {
                other.masks.remove(&k);
                sensitive += usize::from(view_and_audit(&mut other, pos, end) != expected);
            }
        }
        assert!(sensitive > 0);
    }

    fn diverges(text: &str, window: usize) -> bool {
        let mut parser = BlockParser::with_settings(text, 0, window, false);
        let found: Vec<crate::Block> = parser.by_ref().collect();
        found != sequential(text)
            || parser.fallbacks() > 0
            || parser.stuck_hits() > 0
            || parser.grown > 0
    }

    fn shrink(mut text: String, window: usize) -> String {
        let mut chunk = text.len() / 2;
        while chunk >= 1 {
            let mut i = 0;
            while i + chunk <= text.len() {
                let candidate = (text.is_char_boundary(i) && text.is_char_boundary(i + chunk))
                    .then(|| format!("{}{}", &text[..i], &text[i + chunk..]))
                    .filter(|candidate| diverges(candidate, window));
                match candidate {
                    Some(candidate) => text = candidate,
                    None => i += 1,
                }
            }
            chunk /= 2;
        }
        text
    }

    #[test]
    #[ignore = "long seeded hunt; run in release with --ignored"]
    fn long_seeded_hunt() {
        let var = |name: &str, default: u64| {
            std::env::var(name)
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(default)
        };
        let iterations = var("HUNT_ITERS", 20_000);
        let laws = var("HUNT_LAWS", 0) == 1;
        let mut bad = Vec::new();
        for seed in 1..=var("HUNT_SEEDS", 3) {
            for lines in [false, true] {
                let mut rng = Seeded(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
                let mut fallbacks = 0;
                let mut found = 0;
                for _ in 0..iterations {
                    let text = hunt_document(&mut |n| rng.below(n), lines);
                    let window = [1, 2, 3, 5, 8, 13, 40, 100, 16 * 1024, usize::MAX][rng.below(10)];
                    let mut parser = BlockParser::with_settings(&text, 0, window, false);
                    parser.by_ref().for_each(drop);
                    fallbacks += parser.fallbacks();
                    let failed = if laws {
                        let case = super::restart_case(&text, window);
                        (!case.failures.is_empty()).then(|| format!("{:?}", case.failures))
                    } else {
                        diverges(&text, window)
                            .then(|| format!("{:?}", shrink(text.clone(), window)))
                    };
                    if let Some(failure) = failed {
                        found += 1;
                        bad.push(format!("{text:?} window {window}: {failure}"));
                    }
                }
                println!(
                    "seed {seed} {}: {found} bad of {iterations}, {fallbacks} exact reparses",
                    if lines { "lines" } else { "fragments" }
                );
            }
        }
        assert!(bad.is_empty(), "{}", bad.join("\n"));
    }

    #[test]
    fn tiny_windows_handle_restarts_inside_one_root() {
        let text = "- $$\n  a\n  $$\n- $$\n  b ?> c\n- x\n  $$\n\n$$\nz\n";
        for window in 1..text.len() + 2 {
            assert_eq!(
                blocks(text, window),
                blocks(text, usize::MAX),
                "window {window}"
            );
        }
    }

    #[test]
    fn tiny_windows_keep_definitions_with_the_paragraph_they_open() {
        let text = "x\n\n[a]: /u\n[b]: /v\n2) y\n\nz\n";
        let whole = blocks(text, usize::MAX);
        assert_eq!(whole.len(), 4);
        assert_eq!(whole[2].kind, crate::BlockKind::Paragraph);
        for window in 1..text.len() + 2 {
            assert_eq!(
                blocks(text, window),
                blocks(text, usize::MAX),
                "window {window}"
            );
        }
    }

    fn container_widths(text: &str, window: usize) -> (Vec<String>, usize) {
        let mut parser = BlockParser::with_settings(text, 0, window, false);
        parser.laws = Some(Laws::default());
        parser.by_ref().for_each(drop);
        let laws = parser.laws.take().unwrap_or_default();
        (laws.widths, laws.deepest)
    }

    fn container_depth(text: &str) -> usize {
        use pulldown_cmark::{Event, Options, Parser, Tag, TagEnd};
        let mut depth = 0usize;
        let mut deepest = 0;
        for event in Parser::new_ext(text, Options::empty()) {
            match event {
                Event::Start(Tag::Item | Tag::BlockQuote(_)) => {
                    depth += 1;
                    deepest = deepest.max(depth);
                }
                Event::End(TagEnd::Item | TagEnd::BlockQuote(_)) => depth -= 1,
                _ => {}
            }
        }
        deepest
    }

    #[test]
    fn each_container_adds_at_most_seventeen_bytes_to_the_synthetic_prefix() {
        let openers = [
            "- ",
            "* ",
            "+ ",
            "1. ",
            "2) ",
            "123456789. ",
            "123456789) ",
            "   123456789.    ",
            "   -    ",
            "\t- ",
            "-\t",
            "1.\t",
            "123456789.\t",
            "   >\t",
            "> ",
            ">",
            "   > ",
            " >\t",
            "  -\t",
        ];
        let mut deep = std::collections::BTreeSet::new();
        for first in openers {
            for second in openers {
                let mut text = String::new();
                let mut pad = String::new();
                for depth in 0..12 {
                    let marker = if depth % 2 == 0 { first } else { second };
                    text.push_str(&format!("{pad}{marker}a\n\n"));
                    let width = expand_tabs(format!("{pad}{marker}").as_bytes(), 0).0.len();
                    pad = if marker.trim_start().starts_with('>') {
                        format!("{pad}{marker}")
                    } else {
                        " ".repeat(width)
                    };
                }
                for _ in 0..3 {
                    text.push_str(&format!("{pad}$$\n{pad}x\n{pad}$$\n{pad}a\n"));
                }
                let nested = container_depth(&text);
                for window in [1, 7, 64] {
                    let (wide, deepest) = container_widths(&text, window);
                    assert!(
                        wide.is_empty(),
                        "{first:?}/{second:?} window {window}: {wide:?}"
                    );
                    if nested == 12 && deepest == 12 {
                        deep.insert(first);
                        deep.insert(second);
                    }
                }
            }
        }
        let missing: Vec<_> = openers.iter().filter(|o| !deep.contains(*o)).collect();
        assert!(
            missing.is_empty(),
            "never reached twelve levels: {missing:?}"
        );
    }

    proptest! {
        #![proptest_config(ProptestConfig { cases: 2000, failure_persistence: None, ..ProptestConfig::default() })]

        #[test]
        fn container_widths_stay_within_seventeen_bytes_on_container_mixes(
            text in container_mix(),
            window in 1usize..64,
        ) {
            let (wide, _) = container_widths(&text, window);
            prop_assert!(wide.is_empty(), "{:?}", wide);
        }

        #[test]
        fn expanding_tabs_at_most_quadruples_the_bytes(
            bytes in prop::collection::vec(prop::sample::select(&b"\t\n a>-"[..]), 0..200),
        ) {
            let (text, _) = expand_tabs(&bytes, 0);
            prop_assert!(text.len() <= 4 * bytes.len());
        }
    }

    pub(crate) fn overshoot_document(
        prefix: &str,
        fill: &str,
        dense: &str,
        bytes: usize,
    ) -> String {
        let mut text = fill.repeat(bytes / fill.len());
        text.push_str(&dense.repeat(bytes / 4 / dense.len()));
        text.push_str(&format!("{prefix}{}\n", "y".repeat(bytes)));
        text
    }

    #[test]
    fn a_long_last_line_does_not_make_every_window_overshoot() {
        for (name, prefix, fill, dense, bytes) in [
            ("quote", "> ", "> a\n>\n", "> $$\n> x\n> $$\n>\n", 24_000),
            ("top", "", "a\n\n", "$$\nx\n$$\n\n", 10_000),
        ] {
            let text = overshoot_document(prefix, fill, dense, bytes);
            let (found, fed, fallbacks) = restarting(&text, 16 * 1024);
            assert_eq!(fallbacks, 0, "{name}");
            assert_eq!(found, sequential(&text), "{name}");
            assert!(
                fed <= 4 * text.len(),
                "{name}: fed {fed} bytes for {} bytes",
                text.len()
            );
        }
    }

    pub(crate) fn staircase(depth: usize, lines: usize, quotes: bool) -> String {
        let mut text = String::new();
        for k in 0..depth {
            if quotes {
                text.push_str(&format!("{}a\n", "> ".repeat(k + 1)));
            } else {
                text.push_str(&format!("{}- a\n", "  ".repeat(k)));
            }
        }
        let pad = if quotes {
            "> ".repeat(depth)
        } else {
            "  ".repeat(depth)
        };
        for _ in 0..lines {
            text.push_str(&format!("{pad}- $$\n"));
        }
        text
    }

    pub(crate) fn item_staircase(depth: usize) -> String {
        let mut text = String::new();
        for k in 0..depth {
            text.push_str(&format!("{}- a\n", "  ".repeat(k)));
        }
        let pad = "  ".repeat(depth);
        for _ in 0..4 * depth {
            text.push_str(&format!("{pad}- $$\n"));
        }
        text
    }

    pub(crate) fn quote_staircase(depth: usize) -> String {
        let mut text = String::new();
        for k in 0..depth {
            text.push_str(&format!("{}a\n", "> ".repeat(k + 1)));
        }
        let pre = "> ".repeat(depth);
        for _ in 0..4 * depth {
            text.push_str(&format!("{pre}- $$\n"));
        }
        text
    }

    fn staircase_bound(head: usize, depth: usize, line: usize, lines: usize, n: usize) -> usize {
        let synthetic = 2 * head + 7 * depth;
        PARSES_PER_LINE * (synthetic + 2 * line) * lines + 4 * n
    }

    #[test]
    fn staircases_match_sequential_masking_within_the_depth_bound() {
        for depth in [4, 8, 16, 30, 32, 40] {
            for lines in [4 * depth, 400] {
                for (name, text) in [
                    ("items", staircase(depth, lines, false)),
                    ("quotes", staircase(depth, lines, true)),
                ] {
                    let mut parser = BlockParser::with_settings(&text, 0, 16 * 1024, false);
                    let found: Vec<crate::Block> = parser.by_ref().collect();
                    let fed = parser.parsed_bytes();
                    assert_eq!(parser.fallbacks(), 0, "{name} depth {depth}");
                    if lines == 4 * depth {
                        assert_eq!(found, sequential(&text), "{name} depth {depth}");
                    }
                    let line = 2 * depth + 5;
                    let head = text.len() - line * lines;
                    let bound = staircase_bound(head, depth, line, lines, text.len());
                    assert!(
                        fed <= bound,
                        "{name} depth {depth} x{lines}: fed {fed} bytes, bound {bound}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_position_past_the_fix_cap_stays_unmasked_after_earlier_fixes() {
        let text = "$$\nx\n$$\n\n$$\ny\n$$\n";
        let site = 9;
        let mut parser = BlockParser::with_settings(text, 0, usize::MAX, true);
        for fix in [Fix::Add, Fix::Remove, Fix::Add, Fix::Remove] {
            assert!(parser.apply(Problem { at: site, fix }));
            assert_eq!(parser.stuck_hits(), 0);
        }
        assert!(parser.apply(Problem {
            at: site,
            fix: Fix::Add
        }));
        assert_eq!(parser.stuck_hits(), 1);
        assert!(!parser.masks.contains_key(&site));
        assert!(parser.apply(Problem {
            at: 0,
            fix: Fix::Add
        }));
        let roots = parse_shadow(&parser.shadow(0, text.len()));
        let audit = parser.audit(&roots, roots.len(), 0, text.len());
        assert!(
            audit.problems.iter().all(|problem| problem.at != site),
            "{:?}",
            audit.problems
        );
        assert!(!parser.masks.contains_key(&site));
    }
}
