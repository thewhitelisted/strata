use std::collections::BTreeMap;

use crate::conformance::comrak_verdict;
use crate::differential::{Verdict, pulldown_verdict};
use crate::{Edit, parse, reparse};

const ALPHABET: &[&str] = &[
    "", "x", "- x", "-", "1. x", "> x", ">", "    x", "\tx", "  x", "```", "````", "~~~", "~~~~",
    "$$", "$$ x", "x $$", "$$$$", "\\$$", "===", "---", "# h", "<pre>", "</pre>", "<!--", "-->",
    "<div>", "</div>", "<x-y>", "</x-y>", "[b]:", "/u", "\"t\"",
];

#[derive(Clone, Copy)]
enum Wrap {
    Plain,
    Quote,
    Item,
}

const WRAPS: [Wrap; 3] = [Wrap::Plain, Wrap::Quote, Wrap::Item];

fn render(lines: &[usize], wrap: Wrap) -> String {
    let mut out = String::new();
    for (i, &l) in lines.iter().enumerate() {
        match wrap {
            Wrap::Plain => {}
            Wrap::Quote => out.push_str("> "),
            Wrap::Item => out.push_str(if i == 0 { "- " } else { "  " }),
        }
        out.push_str(ALPHABET[l]);
        out.push('\n');
    }
    out
}

fn minimal_edit(old: &str, new: &str) -> Edit {
    let (a, b) = (old.as_bytes(), new.as_bytes());
    let prefix = a.iter().zip(b).take_while(|(x, y)| x == y).count();
    let room = a.len().min(b.len()) - prefix;
    let suffix = a
        .iter()
        .rev()
        .zip(b.iter().rev())
        .take(room)
        .take_while(|(x, y)| x == y)
        .count();
    Edit {
        start: prefix,
        old_end: a.len() - suffix,
        new_end: b.len() - suffix,
    }
}

#[derive(Default)]
struct Tally {
    documents: usize,
    pulldown: usize,
    pulldown_agree: usize,
    comrak: usize,
    comrak_agree: usize,
    reparses: usize,
    classes: BTreeMap<&'static str, usize>,
    failures: Vec<String>,
}

impl Tally {
    fn record(&mut self, verdict: Verdict, agree: fn(&mut Self)) {
        match verdict {
            Verdict::Agree => agree(self),
            Verdict::Diverge(class) => *self.classes.entry(class).or_default() += 1,
            Verdict::Mismatch(m) => self.failures.push(m),
        }
    }

    fn merge(&mut self, other: Self) {
        self.documents += other.documents;
        self.pulldown += other.pulldown;
        self.pulldown_agree += other.pulldown_agree;
        self.comrak += other.comrak;
        self.comrak_agree += other.comrak_agree;
        self.reparses += other.reparses;
        for (k, v) in other.classes {
            *self.classes.entry(k).or_default() += v;
        }
        self.failures.extend(other.failures);
    }
}

fn check_oracles(text: &str, tally: &mut Tally) {
    tally.documents += 1;
    tally.comrak += 1;
    tally.record(comrak_verdict(text), |t| t.comrak_agree += 1);
    if !text.contains("$$") {
        tally.pulldown += 1;
        tally.record(pulldown_verdict(text), |t| t.pulldown_agree += 1);
    }
}

fn edits(lines: &[usize]) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    for i in 0..lines.len() {
        for a in 0..ALPHABET.len() {
            if a != lines[i] {
                let mut next = lines.to_vec();
                next[i] = a;
                out.push(next);
            }
        }
        let mut next = lines.to_vec();
        next.remove(i);
        out.push(next);
    }
    for i in 0..=lines.len() {
        for a in 0..ALPHABET.len() {
            let mut next = lines.to_vec();
            next.insert(i, a);
            out.push(next);
        }
    }
    out
}

fn check_reparse(lines: &[usize], wrap: Wrap, tally: &mut Tally) {
    let old = render(lines, wrap);
    let previous = parse(&old);
    for next in edits(lines) {
        let new = render(&next, wrap);
        let edit = minimal_edit(&old, &new);
        tally.reparses += 1;
        let ok = reparse(&previous, &new, edit).is_ok_and(|r| r.document == parse(&new));
        if !ok {
            tally
                .failures
                .push(format!("reparse {old:?} -> {new:?} with {edit:?}"));
        }
    }
}

fn sequences(len: usize, first: usize) -> impl Iterator<Item = Vec<usize>> {
    let n = ALPHABET.len();
    let rest = len - 1;
    (0..n.pow(u32::try_from(rest).expect("the line count is small"))).map(move |mut k| {
        let mut lines = vec![first];
        for _ in 0..rest {
            lines.push(k % n);
            k /= n;
        }
        lines
    })
}

fn env_usize(name: &str, default: usize) -> usize {
    std::env::var(name)
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(default)
}

fn run(max_lines: usize, max_reparse_lines: usize) -> Tally {
    let threads = env_usize("STRATA_THREADS", 4);
    let mut total = Tally::default();
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads)
            .map(|w| {
                scope.spawn(move || {
                    let mut tally = Tally::default();
                    for first in (0..ALPHABET.len()).filter(|f| f % threads == w) {
                        for len in 1..=max_lines {
                            for lines in sequences(len, first) {
                                for wrap in WRAPS {
                                    check_oracles(&render(&lines, wrap), &mut tally);
                                    if len <= max_reparse_lines {
                                        check_reparse(&lines, wrap, &mut tally);
                                    }
                                }
                            }
                        }
                    }
                    tally
                })
            })
            .collect();
        for w in workers {
            total.merge(w.join().expect("a worker thread finishes"));
        }
    });
    total
}

#[test]
#[ignore = "minutes in release; run with --release -- --ignored"]
fn every_short_document_matches_the_oracles_and_reparses_like_parse() {
    let max_lines = env_usize("STRATA_EXHAUSTIVE_LINES", 4);
    let max_reparse_lines = env_usize("STRATA_EXHAUSTIVE_REPARSE_LINES", 3);
    let started = std::time::Instant::now();
    let mut tally = run(max_lines, max_reparse_lines);
    println!(
        "alphabet {} lines, up to {max_lines} lines in {} wraps, reparse up to {max_reparse_lines} lines: {} documents, comrak {} ({} agree), pulldown {} ({} agree), {} reparses, {:?}",
        ALPHABET.len(),
        WRAPS.len(),
        tally.documents,
        tally.comrak,
        tally.comrak_agree,
        tally.pulldown,
        tally.pulldown_agree,
        tally.reparses,
        started.elapsed()
    );
    for (class, count) in &tally.classes {
        println!("{count:>9}  {class}");
    }
    tally.failures.sort_by_key(String::len);
    let shown: Vec<&String> = tally.failures.iter().take(25).collect();
    assert!(
        tally.failures.is_empty(),
        "{} unexplained disagreements; smallest:\n{}",
        tally.failures.len(),
        shown
            .iter()
            .map(|s| s.as_str())
            .collect::<Vec<_>>()
            .join("\n")
    );
}

enum Expect {
    Agree,
    Diverge(&'static str),
    NotCompared,
}

const TRIAGED: &[(&str, Expect, Expect)] = &[
    (" </pre>        ", Expect::Agree, Expect::Agree),
    (
        "- x\n>\t1.\n",
        Expect::Diverge("garbled list marker"),
        Expect::Agree,
    ),
    ("   $$\n```\n  ```\n", Expect::NotCompared, Expect::Agree),
    (
        ">\t1.\n",
        Expect::Diverge("garbled list marker"),
        Expect::Agree,
    ),
    ("- - \n\n$", Expect::Diverge("span ends"), Expect::Agree),
    ("$$\n- $$\n", Expect::NotCompared, Expect::Diverge("S2")),
    ("-\t\n \t- x\n", Expect::Diverge("span ends"), Expect::Agree),
    (
        "-\n  \n  > x\n",
        Expect::Agree,
        Expect::Diverge("empty item keeps"),
    ),
    (
        "- - x\n</pre>\n",
        Expect::Agree,
        Expect::Diverge("raw-tag end tag"),
    ),
    (
        "- - [b]:\n<x-y>\n",
        Expect::Agree,
        Expect::Diverge("type-7"),
    ),
    (
        "- </pre>\n      \n",
        Expect::Diverge("span ends"),
        Expect::Agree,
    ),
    (
        "---[b]:\n- - [b]:\n===\n",
        Expect::Diverge("lazy setext-like"),
        Expect::Agree,
    ),
    ("> - ```\n  > \n", Expect::Agree, Expect::Agree),
    ("> 1.\n  > \n", Expect::Diverge("span ends"), Expect::Agree),
    ("- $$\n> <!X\n>\n", Expect::NotCompared, Expect::Agree),
    ("> - 1.\n  >\n", Expect::Diverge("span ends"), Expect::Agree),
    (
        "- - x\n<a b=\"c\">\n",
        Expect::Agree,
        Expect::Diverge("type-7"),
    ),
    (" ```[b]:\n    ", Expect::Agree, Expect::Agree),
    ("- x\n<x-y>\n", Expect::Agree, Expect::Diverge("type-7")),
    (
        "- $$\n1. x\n> - x\n  <a b=\"c\">\n",
        Expect::NotCompared,
        Expect::Diverge("type-7"),
    ),
    (
        "- - [b]:\n===\n-->\n",
        Expect::Diverge("lazy setext-like"),
        Expect::Agree,
    ),
    (
        "-\n  \n  $$\n",
        Expect::NotCompared,
        Expect::Diverge("empty item keeps"),
    ),
    (
        "````[b]:\n````\t",
        Expect::Diverge("closing fence followed by a tab"),
        Expect::Agree,
    ),
    ("$$ x\n", Expect::NotCompared, Expect::Diverge("S1")),
    (
        "[b]:\nx\n---\n",
        Expect::Agree,
        Expect::Diverge("after definitions"),
    ),
    ("> x\n<x-y>\n", Expect::Agree, Expect::Diverge("type-7")),
    (
        "- >\n  [b]:\n  x\n",
        Expect::Agree,
        Expect::Diverge("trailing link definitions"),
    ),
    ("<!--\nx\n-->\n", Expect::Agree, Expect::Agree),
    ("#\n", Expect::Agree, Expect::Agree),
    (" - x\n", Expect::Agree, Expect::Agree),
    (
        "[a]: /u\n---\n",
        Expect::Agree,
        Expect::Diverge("after definitions"),
    ),
    ("    a\n      \n    b\n", Expect::Agree, Expect::Agree),
    ("    a\n   \n", Expect::Agree, Expect::Agree),
    ("```\r\n\r\nx\r\n```\r\n", Expect::Agree, Expect::Agree),
    ("```\n  ", Expect::Agree, Expect::Agree),
];

fn check(name: &str, text: &str, verdict: Verdict, expect: &Expect) -> Option<String> {
    let ok = match (&verdict, expect) {
        (Verdict::Agree, Expect::Agree) => true,
        (Verdict::Diverge(class), Expect::Diverge(key)) => class.contains(key),
        _ => false,
    };
    let shown = match verdict {
        Verdict::Agree => "agree".to_owned(),
        Verdict::Diverge(class) => format!("diverge: {class}"),
        Verdict::Mismatch(m) => format!("mismatch: {m}"),
    };
    (!ok).then(|| format!("{name} on {text:?}: {shown}"))
}

#[test]
fn every_triaged_case_keeps_its_verdict() {
    let mut wrong = Vec::new();
    for (text, pulldown, comrak) in TRIAGED {
        if !matches!(pulldown, Expect::NotCompared) {
            wrong.extend(check("pulldown", text, pulldown_verdict(text), pulldown));
        }
        if !matches!(comrak, Expect::NotCompared) {
            wrong.extend(check("comrak", text, comrak_verdict(text), comrak));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
