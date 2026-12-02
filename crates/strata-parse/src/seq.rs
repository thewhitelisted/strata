#[cfg(test)]
use std::cell::Cell;
use std::sync::Arc;

use crate::model::Block;

#[cfg(test)]
thread_local! {
    static NODES_BUILT: Cell<usize> = const { Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn nodes_built() -> usize {
    NODES_BUILT.with(Cell::get)
}

#[derive(Clone)]
struct Entry {
    lead: usize,
    block: Arc<Block>,
    resume: bool,
}

impl Entry {
    fn bytes(&self) -> usize {
        self.lead + self.block.span.end
    }
}

struct Node {
    entry: Entry,
    left: Tree,
    right: Tree,
    height: u8,
    count: usize,
    bytes: usize,
}

type Tree = Option<Arc<Node>>;

fn height(t: &Tree) -> u8 {
    t.as_ref().map_or(0, |n| n.height)
}

fn count(t: &Tree) -> usize {
    t.as_ref().map_or(0, |n| n.count)
}

fn bytes(t: &Tree) -> usize {
    t.as_ref().map_or(0, |n| n.bytes)
}

fn node(left: Tree, entry: Entry, right: Tree) -> Tree {
    #[cfg(test)]
    NODES_BUILT.with(|c| c.set(c.get() + 1));
    Some(Arc::new(Node {
        height: height(&left).max(height(&right)) + 1,
        count: count(&left) + count(&right) + 1,
        bytes: bytes(&left) + bytes(&right) + entry.bytes(),
        entry,
        left,
        right,
    }))
}

fn parts(t: &Arc<Node>) -> (Tree, Entry, Tree) {
    (t.left.clone(), t.entry.clone(), t.right.clone())
}

fn rotate_left(t: Tree) -> Tree {
    let n = t?;
    let (l, e, r) = parts(&n);
    let Some(rn) = r else {
        return node(l, e, None);
    };
    let (rl, re, rr) = parts(&rn);
    node(node(l, e, rl), re, rr)
}

fn rotate_right(t: Tree) -> Tree {
    let n = t?;
    let (l, e, r) = parts(&n);
    let Some(ln) = l else {
        return node(None, e, r);
    };
    let (ll, le, lr) = parts(&ln);
    node(ll, le, node(lr, e, r))
}

fn join_right(left: Arc<Node>, entry: Entry, right: Tree) -> Tree {
    let (l, k, c) = parts(&left);
    if height(&c) <= height(&right) + 1 {
        let t = node(c, entry, right);
        if height(&t) <= height(&l) + 1 {
            node(l, k, t)
        } else {
            rotate_left(node(l, k, rotate_right(t)))
        }
    } else {
        let t = match c {
            Some(c) => join_right(c, entry, right),
            None => node(None, entry, right),
        };
        let lifted = height(&t) > height(&l) + 1;
        let joined = node(l, k, t);
        if lifted { rotate_left(joined) } else { joined }
    }
}

fn join_left(left: Tree, entry: Entry, right: Arc<Node>) -> Tree {
    let (c, k, r) = parts(&right);
    if height(&c) <= height(&left) + 1 {
        let t = node(left, entry, c);
        if height(&t) <= height(&r) + 1 {
            node(t, k, r)
        } else {
            rotate_right(node(rotate_left(t), k, r))
        }
    } else {
        let t = match c {
            Some(c) => join_left(left, entry, c),
            None => node(left, entry, None),
        };
        let lifted = height(&t) > height(&r) + 1;
        let joined = node(t, k, r);
        if lifted { rotate_right(joined) } else { joined }
    }
}

fn join(left: Tree, entry: Entry, right: Tree) -> Tree {
    match (left, right) {
        (Some(l), r) if l.height > height(&r) + 1 => join_right(l, entry, r),
        (l, Some(r)) if r.height > height(&l) + 1 => join_left(l, entry, r),
        (l, r) => node(l, entry, r),
    }
}

fn split(t: &Tree, i: usize) -> (Tree, Tree) {
    let Some(n) = t else {
        return (None, None);
    };
    let left = count(&n.left);
    if i <= left {
        let (ll, lr) = split(&n.left, i);
        (ll, join(lr, n.entry.clone(), n.right.clone()))
    } else {
        let (rl, rr) = split(&n.right, i - left - 1);
        (join(n.left.clone(), n.entry.clone(), rl), rr)
    }
}

fn pop_first(t: &Tree) -> Option<(Entry, Tree)> {
    let n = t.as_ref()?;
    match pop_first(&n.left) {
        Some((first, rest)) => Some((first, join(rest, n.entry.clone(), n.right.clone()))),
        None => Some((n.entry.clone(), n.right.clone())),
    }
}

fn concat(left: Tree, right: Tree) -> Tree {
    match pop_first(&right) {
        Some((first, rest)) => join(left, first, rest),
        None => left,
    }
}

fn build(entries: &[Entry]) -> Tree {
    if entries.is_empty() {
        return None;
    }
    let mid = entries.len() / 2;
    node(
        build(&entries[..mid]),
        entries[mid].clone(),
        build(&entries[mid + 1..]),
    )
}

#[derive(Clone, Default)]
pub(crate) struct Blocks {
    root: Tree,
}

pub(crate) struct Located<'a> {
    pub(crate) start: usize,
    pub(crate) block: &'a Block,
    pub(crate) resume: bool,
}

impl Located<'_> {
    pub(crate) fn end(&self) -> usize {
        self.start + self.block.span.end
    }

    pub(crate) fn absolute(&self) -> Block {
        let mut block = self.block.clone();
        block.shift(self.start as isize);
        block
    }
}

impl Blocks {
    pub(crate) fn len(&self) -> usize {
        count(&self.root)
    }

    pub(crate) fn bytes(&self) -> usize {
        bytes(&self.root)
    }

    fn entries(blocks: Vec<(Block, bool)>, mut end: usize) -> Vec<Entry> {
        blocks
            .into_iter()
            .map(|(mut block, resume)| {
                let start = block.span.start;
                let lead = start.saturating_sub(end);
                end = block.span.end;
                block.shift(-(start as isize));
                Entry {
                    lead,
                    block: Arc::new(block),
                    resume,
                }
            })
            .collect()
    }

    pub(crate) fn from_blocks(blocks: Vec<(Block, bool)>) -> Self {
        Self {
            root: build(&Self::entries(blocks, 0)),
        }
    }

    pub(crate) fn append(self, blocks: Vec<(Block, bool)>) -> Self {
        let tail = build(&Self::entries(blocks, self.bytes()));
        Self {
            root: concat(self.root, tail),
        }
    }

    pub(crate) fn append_moved(self, suffix: Self, first_start: usize) -> Self {
        let Some((mut first, rest)) = pop_first(&suffix.root) else {
            return self;
        };
        first.lead = first_start.saturating_sub(self.bytes());
        Self {
            root: join(self.root, first, rest),
        }
    }

    pub(crate) fn prefix(&self, k: usize) -> Self {
        Self {
            root: split(&self.root, k).0,
        }
    }

    pub(crate) fn suffix(&self, k: usize) -> Self {
        Self {
            root: split(&self.root, k).1,
        }
    }

    pub(crate) fn get(&self, mut i: usize) -> Option<Located<'_>> {
        let mut t = &self.root;
        let mut offset = 0;
        loop {
            let n = t.as_ref()?;
            let left = count(&n.left);
            if i < left {
                t = &n.left;
            } else if i == left {
                return Some(Located {
                    start: offset + bytes(&n.left) + n.entry.lead,
                    block: &n.entry.block,
                    resume: n.entry.resume,
                });
            } else {
                i -= left + 1;
                offset += bytes(&n.left) + n.entry.bytes();
                t = &n.right;
            }
        }
    }

    pub(crate) fn starting_at_or_before(&self, at: usize) -> usize {
        let mut t = &self.root;
        let mut offset = 0;
        let mut found = 0;
        while let Some(n) = t {
            let start = offset + bytes(&n.left) + n.entry.lead;
            if start <= at {
                found += count(&n.left) + 1;
                offset += bytes(&n.left) + n.entry.bytes();
                t = &n.right;
            } else {
                t = &n.left;
            }
        }
        found
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = Located<'_>> + '_ {
        let mut stack: Vec<(&Arc<Node>, usize)> = Vec::new();
        let mut current = (&self.root, 0usize);
        std::iter::from_fn(move || {
            while let Some(n) = current.0 {
                stack.push((n, current.1));
                current = (&n.left, current.1);
            }
            let (n, offset) = stack.pop()?;
            let start = offset + bytes(&n.left) + n.entry.lead;
            current = (&n.right, start + n.entry.block.span.end);
            Some(Located {
                start,
                block: &n.entry.block,
                resume: n.entry.resume,
            })
        })
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::Blocks;
    use crate::model::{Block, BlockKind, Span};

    fn blocks(spans: &[(usize, usize)]) -> Vec<(Block, bool)> {
        spans
            .iter()
            .map(|&(a, b)| {
                let block = Block {
                    span: Span::new(a, b),
                    kind: BlockKind::Paragraph,
                    children: Vec::new(),
                    inlines: Vec::new(),
                };
                (block, a % 2 == 0)
            })
            .collect()
    }

    fn layout(n: usize, gaps: &[usize]) -> Vec<(usize, usize)> {
        let mut pos = 0;
        (0..n)
            .map(|i| {
                let start = pos + gaps[i % gaps.len()];
                pos = start + 1 + i % 3;
                (start, pos)
            })
            .collect()
    }

    fn spans(b: &Blocks) -> Vec<(usize, usize)> {
        b.iter().map(|l| (l.start, l.end())).collect()
    }

    fn balanced(b: &Blocks) -> bool {
        fn check(t: &super::Tree) -> Option<u8> {
            let Some(n) = t else { return Some(0) };
            let l = check(&n.left)?;
            let r = check(&n.right)?;
            (l.abs_diff(r) <= 1 && n.height == l.max(r) + 1).then_some(n.height)
        }
        check(&b.root).is_some()
    }

    proptest! {
        #![proptest_config(ProptestConfig { cases: 2000, failure_persistence: None, ..ProptestConfig::default() })]

        #[test]
        fn splices_match_vector_splices(
            n in 0usize..80,
            gaps in prop::collection::vec(0usize..3, 1..4),
            cut in 0usize..90,
            resume in 0usize..90,
            middle in 0usize..5,
            delta in 0usize..4,
        ) {
            let spans_all = layout(n, &gaps);
            let tree = Blocks::from_blocks(blocks(&spans_all));
            prop_assert!(balanced(&tree));
            prop_assert_eq!(spans(&tree), spans_all.clone());
            let cut = cut.min(n);
            let resume = resume.clamp(cut, n);
            let prefix_end = if cut == 0 { 0 } else { spans_all[cut - 1].1 };
            let mid: Vec<(usize, usize)> = (0..middle)
                .map(|i| (prefix_end + 2 * i + 1, prefix_end + 2 * i + 2))
                .collect();
            let mid_end = mid.last().map_or(prefix_end, |m| m.1);
            let mut expected = spans_all[..cut].to_vec();
            expected.extend(&mid);
            let first_start = mid_end + delta;
            if let Some(&(old_first, _)) = spans_all.get(resume) {
                let shift = first_start as isize - old_first as isize;
                for &(a, b) in &spans_all[resume..] {
                    expected.push(((a as isize + shift) as usize, (b as isize + shift) as usize));
                }
            }
            let spliced = tree
                .prefix(cut)
                .append(blocks(&mid))
                .append_moved(tree.suffix(resume), first_start);
            prop_assert!(balanced(&spliced));
            prop_assert_eq!(spans(&spliced), expected.clone());
            prop_assert_eq!(spliced.len(), expected.len());
            for (i, &(a, _)) in expected.iter().enumerate() {
                prop_assert_eq!(spliced.get(i).map(|l| l.start), Some(a));
                prop_assert_eq!(spliced.starting_at_or_before(a), i + 1);
            }
            prop_assert_eq!(spans(&tree), spans_all);
        }
    }
}
