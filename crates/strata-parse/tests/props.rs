mod support;

use proptest::prelude::*;

const FRAGMENTS: &[&str] = &[
    "$",
    "$",
    "$$",
    "$$",
    "\\$",
    "`",
    "`",
    "``",
    "```",
    "```rs",
    "~~~",
    "---",
    "---",
    "***",
    "- [",
    "- [ ] ",
    "- [x] ",
    "- [-] ",
    "* ",
    "1. ",
    "2) ",
    "@due(",
    "@sched(2026-12-03)",
    "@",
    ")",
    "(",
    "!high",
    "!low",
    "!",
    "#",
    "#",
    "#tag",
    "# ",
    "## ",
    "\\",
    "\\",
    "<",
    "<",
    ">",
    ">",
    "> ",
    "?>",
    "<?",
    "<div>",
    "<!--",
    "-->",
    "[",
    "]",
    "](",
    "<a b.md>",
    "[a]: /u",
    "\"",
    "'",
    "\n",
    "\n",
    "\n",
    "\n\n",
    "\r\n",
    "\r\n",
    "\r",
    "\t",
    " ",
    " ",
    "  ",
    "    ",
    "a",
    "b c",
    "x^2",
    "5",
    "日本",
    "é",
    "===",
    "|",
    "&amp;",
    "**",
    "_",
];

const LINES: &[&str] = &[
    "[x]: /u\n",
    "[y]: /v\n",
    "a\n",
    "b\n",
    "# h\n",
    "h\n",
    "\n",
    "\n",
    "$$\n",
    "$$ x $$\n",
    "> $$\n",
    "> a\n",
    "- $$\n",
    "  $$\n",
    "- a\n",
    "---\n",
    "===\n",
    "```\n",
];

fn lineish() -> impl Strategy<Value = String> {
    prop::collection::vec(prop::sample::select(LINES), 0..24).prop_map(|parts| parts.concat())
}

fn line_edit_case() -> impl Strategy<Value = (String, usize, usize, String)> {
    (
        lineish(),
        any::<prop::sample::Index>(),
        any::<prop::sample::Index>(),
        prop::sample::select(&["", "# ", "\n", "$$", "[x]: /u\n", "> ", "- ", "a"][..]),
    )
        .prop_map(|(text, a, b, insert)| {
            let bounds = boundaries(&text);
            let x = bounds[a.index(bounds.len())];
            let y = bounds[b.index(bounds.len())];
            (
                text,
                x.min(y),
                x.max(y).min(x.min(y) + 4),
                insert.to_owned(),
            )
        })
}

fn markdownish() -> impl Strategy<Value = String> {
    prop::collection::vec(prop::sample::select(FRAGMENTS), 0..40).prop_map(|parts| parts.concat())
}

fn boundaries(text: &str) -> Vec<usize> {
    text.char_indices()
        .map(|(i, _)| i)
        .chain(std::iter::once(text.len()))
        .collect()
}

fn edit_case() -> impl Strategy<Value = (String, usize, usize, String)> {
    (
        markdownish(),
        any::<prop::sample::Index>(),
        any::<prop::sample::Index>(),
        markdownish(),
    )
        .prop_map(|(text, a, b, insert)| {
            let bounds = boundaries(&text);
            let x = bounds[a.index(bounds.len())];
            let y = bounds[b.index(bounds.len())];
            let insert: String = insert.chars().take(8).collect();
            (text, x.min(y), x.max(y), insert)
        })
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 3000, failure_persistence: None, ..ProptestConfig::default() })]

    #[test]
    fn parse_never_panics_on_arbitrary_strings(text in any::<String>()) {
        let doc = strata_parse::parse(&text);
        prop_assert!(support::check_invariants(&text, &doc).is_ok());
    }

    #[test]
    fn partition_and_range_invariants_hold(text in markdownish()) {
        let doc = strata_parse::parse(&text);
        if let Err(e) = support::check_invariants(&text, &doc) {
            return Err(TestCaseError::fail(format!("{e}\n{text:?}\n{}", support::render(&text, &doc))));
        }
    }

    #[test]
    fn incremental_equals_full_parse((text, start, end, insert) in edit_case()) {
        if let Err(e) = support::check_incremental(&text, start, end, &insert) {
            return Err(TestCaseError::fail(e));
        }
    }

    #[test]
    fn incremental_equals_full_parse_on_whole_lines((text, start, end, insert) in line_edit_case()) {
        if let Err(e) = support::check_incremental(&text, start, end, &insert) {
            return Err(TestCaseError::fail(e));
        }
    }
}

#[test]
fn large_documents_cross_parse_windows() {
    let unit = "# Head #t\n\npara $x$ @due(1) [l](<a b.md>)\n\n- [ ] task !high @due(2026-01-01)\n  - [-] sub\n\n$$\nx\n\n- y\n$$\n\n> quote\n> $$\n> z\n> $$\n\n```rs\ncode $no$\n\n```\n\n[d]: /u\n\n";
    let mut text = String::from("---\ntags: [a]\n---\n");
    while text.len() < 60_000 {
        text.push_str(unit);
    }
    let doc = strata_parse::parse(&text);
    support::check_invariants(&text, &doc).unwrap();
    let mut rendered = String::new();
    let unit_doc = strata_parse::parse(unit);
    let unit_render = support::render(unit, &unit_doc);
    for line in support::render(&text, &doc).lines().skip(1) {
        rendered.push_str(line);
        rendered.push('\n');
    }
    assert_eq!(
        rendered,
        unit_render.repeat(rendered.len() / unit_render.len())
    );
    for at in [0, 17, 18, 30_003, text.len() - 1, text.len()] {
        let at = (0..=at).rev().find(|&i| text.is_char_boundary(i)).unwrap();
        for insert in ["", "$$\n", "```\n", "---\n", "\n\n"] {
            support::check_incremental(&text, at, at, insert).unwrap();
            let end = (at + 7..text.len())
                .find(|&i| text.is_char_boundary(i))
                .unwrap_or(text.len());
            support::check_incremental(&text, at, end, insert).unwrap();
        }
    }
}
