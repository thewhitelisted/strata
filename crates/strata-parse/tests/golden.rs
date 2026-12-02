mod support;

use strata_parse::{BlockKind, Content, Inline, Span, parse};

const INPUT_SPACE: &[(&str, &str)] = &[
    ("empty input", ""),
    ("only blank lines", "\n\n  \n"),
    ("single char, no newline", "a"),
    ("lone CR line endings", "a\rb\r\r# h\r"),
    ("CRLF line endings", "a\r\nb\r\n\r\n- [ ] t\r\n"),
    ("tabs as indentation", "\t- a\n- b\n\tc"),
    (
        "ATX levels 1, 6, 7 and empty",
        "# a\n###### b\n####### c\n#\n",
    ),
    ("setext headings", "a\n===\nb\n---\n"),
    ("thematic breaks", "***\n- - -\n___\n"),
    ("HTML block", "<div>\n$x$\n</div>\n"),
    (
        "link reference definitions",
        "[a]: /u\n[b]: /v\n  \"t\"\npara",
    ),
    ("frontmatter at byte 0", "---\ntags: a\n---\nx"),
    ("frontmatter not at byte 0", "\n---\ntags: a\n---\n"),
    ("frontmatter unterminated", "---\ntags: a\n"),
    ("frontmatter invalid YAML", "---\n[\n---\n"),
    ("frontmatter empty", "---\n---\n"),
    ("fenced code closed", "```rs\n$a$\n```\n"),
    ("fenced code unterminated", "~~~\n$a$\n\n"),
    ("fence inside list and quote", "- ```\n  x\n> ```\n> y\n"),
    ("indented code", "    $a$\n"),
    ("display math closed", "$$\na\n\n- b\n$$\n"),
    ("display math unterminated", "$$\na\n\n#t"),
    (
        "display math in quote and list",
        "> $$\n> x\n> $$\n- $$\n  y\n  $$\n",
    ),
    ("display math with closer text", "$$ a $$ b\n"),
    ("display math after text", "t\n$$\nx\n$$\n"),
    ("dollar runs", "$$$\n$$$$\n$\n"),
    ("HTML end marker inside math", "$$\n?> x\n$$\n"),
    (
        "inline math boundaries",
        "$a$ $ a$ $a $ $a$5 \\$a$ $5 and $6",
    ),
    ("code spans", "`$x$` ``a`b`` `unclosed"),
    (
        "links angle and plain",
        "[a](<b c.md>) [d](e.md \"t\") ![i](j.png)",
    ),
    (
        "links with > and escapes",
        "[a](<x\\>y>) [b](<x>y>) [c](x>y)",
    ),
    ("nested and failed links", "[a [b](c)](d) [e] (f) [g](h"),
    ("tags", "#a #1 a#b #日本 #x/y-z_1 (#no) #"),
    (
        "task states",
        "- [ ] a\n- [x] b\n- [X] c\n- [-] d\n- [?] e\n",
    ),
    (
        "task tokens",
        "- [ ] t @due(2026-01-01) @every(1w) !high @foo(x)",
    ),
    ("tokens outside tasks", "- plain @due(x) !high\n\n@due(y)"),
    ("tokens in math or code", "- [ ] $@due(x)$ `!high`"),
    ("nested lists", "- a\n  - b\n    - [ ] c\n"),
    ("task in block quote", "> - [ ] q @due(x) #t\n"),
    ("unicode text", "é #ü $α$ [日本](<日 本.md>)\n"),
    ("backslashes", "\\\\$a$ \\# \\@due(x) \\[a](b)"),
    (
        "inline HTML and autolinks",
        "<b title=\"$x$\">#no</b> <http://a/#b> <!-- #c -->",
    ),
    (
        "math and code spans across container prefixes",
        "> $a\n> b$ `c\n> d`\n- > $$\n  > y\n  > $$\n",
    ),
    (
        "dense display math without blank lines",
        "$$\nx\n$$\n$$\n$$\n> $$\n> $$\n> $$\n",
    ),
    (
        "display math that cannot open after definitions",
        "$\n\n[a]: /u\n    $$",
    ),
    (
        "tags with marks, digits and NFD text",
        "#cafe\u{301} #a\u{663} #\u{915}\u{93f} #2024 #_ #a\u{b2}",
    ),
    (
        "frontmatter scalar tags with commas and spaces",
        "---\ntags: '#a, b c,,'\n---\n",
    ),
];

fn check(text: &str) {
    let doc = parse(text);
    if let Err(e) = support::check_invariants(text, &doc) {
        panic!("{e}\n{text:?}\n{}", support::render(text, &doc));
    }
    let bounds: Vec<usize> = text
        .char_indices()
        .map(|(i, _)| i)
        .chain([text.len()])
        .collect();
    for (k, &at) in bounds.iter().enumerate() {
        if let Some(&next) = bounds.get(k + 1) {
            support::check_incremental(text, at, next, "").unwrap_or_else(|e| panic!("{e}"));
        }
        for insert in ["$$", "\n", "`", "---\n", "- [ ] ", "#"] {
            support::check_incremental(text, at, at, insert).unwrap_or_else(|e| panic!("{e}"));
        }
    }
}

fn golden(text: &str, expected: &str) {
    let doc = parse(text);
    assert_eq!(support::render(text, &doc), expected, "input {text:?}");
    check(text);
}

#[test]
fn input_space_examples_hold_invariants_and_reparse_exactly() {
    for (class, text) in INPUT_SPACE {
        println!("{class}");
        check(text);
    }
}

#[test]
fn empty_and_blank_input() {
    golden("", "");
    let doc = parse("\n\n  \n");
    assert!(doc.blocks().is_empty());
    assert_eq!(doc.gaps(), [Span::new(0, 5)]);
}

#[test]
fn headings() {
    golden(
        "# One\n## Two ##\n###### Six\n####### seven\n#nospace\n# \nSetext\n===\nLine one\nline two\n---",
        r#########"h1 "One" "# One\n"
h2 "Two" "## Two ##\n"
h6 "Six" "###### Six\n"
para "####### seven\n#nospace\n"
  ~ tag "nospace"
h1 "" "# \n"
h1 "Setext" "Setext\n===\n"
h2 "Line one\nline two" "Line one\nline two\n---"
"#########,
    );
    golden(
        "Title #t\n---\n",
        r#########"h2 "Title #t" "Title #t\n---\n"
  ~ tag "t"
"#########,
    );
    golden(
        "   ## a \\# ##  \n# #tag #\n",
        r#########"h2 "a \\#" "   ## a \\# ##  \n"
h1 "#tag" "# #tag #\n"
  ~ tag "tag"
"#########,
    );
}

#[test]
fn paragraphs_gaps_and_rules() {
    golden(
        "a\nb\n\n\n***\n- - -\n___",
        r#########"para "a\nb\n"
rule "***\n"
rule "- - -\n"
rule "___"
"#########,
    );
    let doc = parse("a\nb\n\n\n***\n");
    assert_eq!(doc.gaps(), [Span::new(4, 6)]);
}

#[test]
fn inline_math_rules() {
    golden(
        "x $a^2$ y",
        r#########"para "x $a^2$ y"
  ~ math "a^2"
"#########,
    );
    golden("$5 and $6", "para \"$5 and $6\"\n");
    golden(
        "\\$5 and \\$6 \\$x$",
        "para \"\\\\$5 and \\\\$6 \\\\$x$\"\n",
    );
    golden("$ a$ and $a $", "para \"$ a$ and $a $\"\n");
    golden(
        "$a$5 $b$.",
        r#########"para "$a$5 $b$."
  ~ math "a$5 $b"
"#########,
    );
    golden(
        "$a\\$b$ $c\\\\$",
        r#########"para "$a\\$b$ $c\\\\$"
  ~ math "a\\$b"
  ~ math "c\\\\"
"#########,
    );
    golden(
        "$5 and $6 and $ a$",
        r#########"para "$5 and $6 and $ a$"
  ~ math "5 and $6 and $ a"
"#########,
    );
    golden(
        "para $x\ny$\n",
        r#########"para "para $x\ny$\n"
  ~ math "x\ny"
"#########,
    );
}

#[test]
fn inline_double_dollar_is_display_math() {
    golden(
        "x $$a\\$$b$$ abcdefgh $$ #t",
        r#########"para "x $$a\\$$b$$ abcdefgh $$ #t"
  ~ dmath "a\\$$b"
  ~ tag "t"
"#########,
    );
    golden(
        "a $$x$$ $$ y $$ and $$unclosed",
        r#########"para "a $$x$$ $$ y $$ and $$unclosed"
  ~ dmath "x"
  ~ dmath " y "
"#########,
    );
    golden(
        "text\n$$\nx\n$$",
        r#########"para "text\n"
displaymath "\nx\n" "$$\nx\n$$"
"#########,
    );
    golden(
        "$$ a $$ b $$",
        r#########"para "$$ a $$ b $$"
  ~ dmath " a "
"#########,
    );
    golden(
        "$$a$$ and $$b$$",
        r#########"para "$$a$$ and $$b$$"
  ~ dmath "a"
  ~ dmath "b"
"#########,
    );
    golden(
        "$$$x$$$",
        r#########"para "$$$x$$$"
  ~ dmath "$x"
"#########,
    );
}

#[test]
fn dollar_inside_code_is_not_math() {
    golden(
        "`$x$` and ``a`$b$`` and `unclosed $y$",
        r#########"para "`$x$` and ``a`$b$`` and `unclosed $y$"
  ~ code "$x$"
  ~ code "a`$b$"
  ~ math "y"
"#########,
    );
    golden(
        "```\n$x$\n```\n    $y$\n",
        r#########"fence info=- "$x$" "```\n$x$\n```\n"
indented "$y$" "    $y$\n"
"#########,
    );
    golden(
        "$a `b$ c`",
        r#########"para "$a `b$ c`"
  ~ math "a `b"
"#########,
    );
}

#[test]
fn display_math_blocks() {
    golden(
        "$$\na\n\n- b\n# c\n$$\nafter #t",
        r#########"displaymath "\na\n\n- b\n# c\n" "$$\na\n\n- b\n# c\n$$\n"
para "after #t"
  ~ tag "t"
"#########,
    );
    golden(
        "$$x$$\n\n  $$ a $$ tail #t",
        r#########"displaymath "x" "$$x$$\n"
para "  $$ a $$ tail #t"
  ~ dmath " a "
  ~ tag "t"
"#########,
    );
    golden(
        "> $$\n> x ?> y\n> $$",
        r#########"quote "> $$\n> x ?> y\n> $$"
  displaymath "\nx ?> y\n" "$$\n> x ?> y\n> $$"
"#########,
    );
    golden(
        "$$>\nx\n$$\n",
        r#########"displaymath ">\nx\n" "$$>\nx\n$$\n"
"#########,
    );
    golden(
        "$$ a \\$$ b $$\n",
        r#########"displaymath " a \\$$ b " "$$ a \\$$ b $$\n"
"#########,
    );
    golden(
        "$$\nx\n$$ tail #t\n\n$$$$\n",
        r#########"displaymath unterminated "\nx\n$$ tail #t\n\n$$$$" "$$\nx\n$$ tail #t\n\n$$$$\n"
"#########,
    );
    golden(
        "$$\nx\n$$$$\n",
        r#########"displaymath unterminated "\nx\n$$$$" "$$\nx\n$$$$\n"
"#########,
    );
    golden(
        "$$\nx$$$\n",
        r#########"displaymath unterminated "\nx$$$" "$$\nx$$$\n"
"#########,
    );
    golden(
        "$$$$\n$$ x\ny $$  \n",
        r#########"displaymath "" "$$$$\n"
displaymath " x\ny " "$$ x\ny $$  \n"
"#########,
    );
}

#[test]
fn display_math_unterminated() {
    golden(
        "$$\nunterminated #t\n\nstill math",
        r#########"displaymath unterminated "\nunterminated #t\n\nstill math" "$$\nunterminated #t\n\nstill math"
"#########,
    );
    golden(
        "- $$\nx\n$$",
        r#########"list "- $$\n"
  item d0 "-" "- $$\n"
    displaymath unterminated "" "$$\n"
para "x\n"
displaymath unterminated "" "$$"
"#########,
    );
    golden(
        "> $$\n> a\n\nb $x$",
        r#########"quote "> $$\n> a\n"
  displaymath unterminated "\na" "$$\n> a\n"
para "b $x$"
  ~ math "x"
"#########,
    );
}

#[test]
fn fenced_and_indented_code() {
    golden(
        "```rs x \n$a$ #t\n```\n",
        r#########"fence info="rs x" "$a$ #t" "```rs x \n$a$ #t\n```\n"
"#########,
    );
    golden(
        "~~~\nno close $x$\n\n",
        r#########"fence info=- "no close $x$\n" "~~~\nno close $x$\n\n"
"#########,
    );
    golden(
        "```\n```",
        r#########"fence info=- "" "```\n```"
"#########,
    );
    golden(
        "    indented $x$ #t\n\nafter",
        r#########"indented "indented $x$ #t" "    indented $x$ #t\n"
para "after"
"#########,
    );
    golden(
        "> ```py\n> $x$\n> ```\n",
        r#########"quote "> ```py\n> $x$\n> ```\n"
  fence info="py" "$x$" "```py\n> $x$\n> ```\n"
"#########,
    );
    golden(
        " ```\n    ",
        r#########"fence info=- "   " " ```\n    "
"#########,
    );
    golden(
        "```\n   ",
        r#########"fence info=- "" "```\n   "
"#########,
    );
}

#[test]
fn frontmatter() {
    golden(
        "---\ntags: [a, '#b']\naliases:\n  - Foo\n  - Bar baz\n---\n# T #x\n",
        r#########"frontmatter tags=["a", "b"] aliases=["Foo", "Bar baz"] "---\ntags: [a, '#b']\naliases:\n  - Foo\n  - Bar baz\n---\n"
h1 "T #x" "# T #x\n"
  ~ tag "x"
"#########,
    );
    golden(
        "---\ntags: '#solo'\naliases: One\n---\n",
        r#########"frontmatter tags=["solo"] aliases=["One"] "---\ntags: '#solo'\naliases: One\n---\n"
"#########,
    );
    golden(
        "---\r\ntags:\r\n  - a\r\n---\r\nx",
        r#########"frontmatter tags=["a"] aliases=[] "---\r\ntags:\r\n  - a\r\n---\r\n"
para "x"
"#########,
    );
}

#[test]
fn frontmatter_invalid_yaml_is_a_diagnostic() {
    golden(
        "---\na: [\n---\nbody #t",
        r#########"frontmatter tags=[] aliases=[] "---\na: [\n---\n"
para "body #t"
  ~ tag "t"
! "---\na: [\n---\n" invalid YAML frontmatter: while parsing a node, did not find expected node content at byte 9 line 3 column 1
"#########,
    );
}

#[test]
fn frontmatter_only_at_byte_zero_and_terminated() {
    golden(
        "\n---\ntags: [a]\n---\n",
        r#########"rule "---\n"
h2 "tags: [a]" "tags: [a]\n---\n"
"#########,
    );
    golden(
        "---\ntags: [a]\nno close",
        r#########"rule "---\n"
para "tags: [a]\nno close"
"#########,
    );
    golden(
        "\u{feff}---\ntags: [a]\n---\n",
        r#########"h2 "\u{feff}---\ntags: [a]" "\u{feff}---\ntags: [a]\n---\n"
"#########,
    );
}

#[test]
fn list_items_and_nesting() {
    golden(
        "- a\n  - b\n    - [ ] c @due(1)\n- d\n\n3) e\n",
        r#########"list "- a\n  - b\n    - [ ] c @due(1)\n- d\n\n"
  item d0 "-" "- a\n  - b\n    - [ ] c @due(1)\n"
    para "a\n"
    list "- b\n    - [ ] c @due(1)\n"
      item d1 "-" "- b\n    - [ ] c @due(1)\n"
        para "b\n"
        list "- [ ] c @due(1)\n"
          item d2 "-" task=open "[ ]" "- [ ] c @due(1)\n"
            para "[ ] c @due(1)\n"
              ~ token "due" "1"
  item d0 "-" "- d\n\n"
    para "d\n"
olist "3) e\n"
  item d0 "3)" "3) e\n"
    para "e\n"
"#########,
    );
    golden(
        "\t- a\n- b\n\tc",
        r#########"indented "- a" "\t- a\n"
list "- b\n\tc"
  item d0 "-" "- b\n\tc"
    para "b\n\tc"
"#########,
    );
}

#[test]
fn quote_prefixes_are_not_inline_text() {
    golden(
        ">a\n>#t\n>> b\n>>#u $x\n>> y$",
        r#########"quote ">a\n>#t\n>> b\n>>#u $x\n>> y$"
  para "a\n>#t\n"
    ~ tag "t"
  quote "> b\n>>#u $x\n>> y$"
    para "b\n>>#u $x\n>> y$"
      ~ tag "u"
      ~ math "x\ny"
"#########,
    );
}

#[test]
fn display_math_candidates_rechecked_after_a_restart() {
    golden(
        "- $$ a $$ b\n- $$ c\n",
        r#########"list "- $$ a $$ b\n- $$ c\n"
  item d0 "-" "- $$ a $$ b\n"
    para "$$ a $$ b\n"
      ~ dmath " a "
  item d0 "-" "- $$ c\n"
    displaymath unterminated " c" "$$ c\n"
"#########,
    );
}

#[test]
fn tight_item_text_around_child_blocks() {
    golden(
        "- a #x\n  # h\n  b #y\n- \\$$ x\n",
        r#########"list "- a #x\n  # h\n  b #y\n- \\$$ x\n"
  item d0 "-" "- a #x\n  # h\n  b #y\n"
    para "a #x\n"
      ~ tag "x"
    h1 "h" "# h\n"
    para "b #y\n"
      ~ tag "y"
  item d0 "-" "- \\$$ x\n"
    para "\\$$ x\n"
"#########,
    );
}

#[test]
fn task_states() {
    golden(
        "- [ ] open\n- [x] done\n- [X] Done\n- [-] cancelled\n- [?] nope\n- [x](link.md)\n- [ ]\n- [ ]tight\n* [-] star\n1. [x] ordered",
        r#########"list "- [ ] open\n- [x] done\n- [X] Done\n- [-] cancelled\n- [?] nope\n- [x](link.md)\n- [ ]\n- [ ]tight\n"
  item d0 "-" task=open "[ ]" "- [ ] open\n"
    para "[ ] open\n"
  item d0 "-" task=done "[x]" "- [x] done\n"
    para "[x] done\n"
  item d0 "-" task=done "[X]" "- [X] Done\n"
    para "[X] Done\n"
  item d0 "-" task=cancelled "[-]" "- [-] cancelled\n"
    para "[-] cancelled\n"
  item d0 "-" "- [?] nope\n"
    para "[?] nope\n"
  item d0 "-" "- [x](link.md)\n"
    para "[x](link.md)\n"
      ~ link "x" -> "link.md"
  item d0 "-" task=open "[ ]" "- [ ]\n"
    para "[ ]\n"
  item d0 "-" "- [ ]tight\n"
    para "[ ]tight\n"
list "* [-] star\n"
  item d0 "*" task=cancelled "[-]" "* [-] star\n"
    para "[-] star\n"
olist "1. [x] ordered"
  item d0 "1." task=done "[x]" "1. [x] ordered"
    para "[x] ordered"
"#########,
    );
}

#[test]
fn task_tokens() {
    golden(
        "- [ ] Draft @sched(2026-12-03) @due(2026-12-05) @every(1w) !high #ml",
        r#########"list "- [ ] Draft @sched(2026-12-03) @due(2026-12-05) @every(1w) !high #ml"
  item d0 "-" task=open "[ ]" "- [ ] Draft @sched(2026-12-03) @due(2026-12-05) @every(1w) !high #ml"
    para "[ ] Draft @sched(2026-12-03) @due(2026-12-05) @every(1w) !high #ml"
      ~ token "sched" "2026-12-03"
      ~ token "due" "2026-12-05"
      ~ token "every" "1w"
      ~ prio High
      ~ tag "ml"
"#########,
    );
    golden(
        "- [-] x @foo(bar baz) @due(not a date) @due() !med !low.",
        r#########"list "- [-] x @foo(bar baz) @due(not a date) @due() !med !low."
  item d0 "-" task=cancelled "[-]" "- [-] x @foo(bar baz) @due(not a date) @due() !med !low."
    para "[-] x @foo(bar baz) @due(not a date) @due() !med !low."
      ~ token "foo" "bar baz"
      ~ token "due" "not a date"
      ~ token "due" ""
      ~ prio Med
      ~ prio Low
"#########,
    );
    golden(
        "- [ ] @Due(x) @due (x) a@due(y) \\@due(z) @1(x) @due(x\n  y) !highest !High",
        r#########"list "- [ ] @Due(x) @due (x) a@due(y) \\@due(z) @1(x) @due(x\n  y) !highest !High"
  item d0 "-" task=open "[ ]" "- [ ] @Due(x) @due (x) a@due(y) \\@due(z) @1(x) @due(x\n  y) !highest !High"
    para "[ ] @Due(x) @due (x) a@due(y) \\@due(z) @1(x) @due(x\n  y) !highest !High"
"#########,
    );
}

#[test]
fn token_needs_a_name() {
    golden(
        "- [ ] x @(a) @b(c) @due(a $) b$",
        r#########"list "- [ ] x @(a) @b(c) @due(a $) b$"
  item d0 "-" task=open "[ ]" "- [ ] x @(a) @b(c) @due(a $) b$"
    para "[ ] x @(a) @b(c) @due(a $) b$"
      ~ token "b" "c"
      ~ token "due" "a $"
"#########,
    );
}

#[test]
fn tokens_only_on_task_items() {
    golden(
        "Not a task @due(x) !high\n\n- plain @due(x) !low\n- [ ] t\n  second para? no, continuation @due(y)\n\n  real second para @due(z)",
        r#########"para "Not a task @due(x) !high\n"
list "- plain @due(x) !low\n- [ ] t\n  second para? no, continuation @due(y)\n\n  real second para @due(z)"
  item d0 "-" "- plain @due(x) !low\n"
    para "plain @due(x) !low\n"
  item d0 "-" task=open "[ ]" "- [ ] t\n  second para? no, continuation @due(y)\n\n  real second para @due(z)"
    para "[ ] t\n  second para? no, continuation @due(y)\n"
      ~ token "due" "y"
    para "real second para @due(z)"
"#########,
    );
}

#[test]
fn tokens_inside_math_or_code_are_not_tokens() {
    golden(
        "- [ ] $@due(x) !high$ `@due(y) !low` $$@every(1w)$$ #t",
        r#########"list "- [ ] $@due(x) !high$ `@due(y) !low` $$@every(1w)$$ #t"
  item d0 "-" task=open "[ ]" "- [ ] $@due(x) !high$ `@due(y) !low` $$@every(1w)$$ #t"
    para "[ ] $@due(x) !high$ `@due(y) !low` $$@every(1w)$$ #t"
      ~ math "@due(x) !high"
      ~ code "@due(y) !low"
      ~ dmath "@every(1w)"
      ~ tag "t"
"#########,
    );
}

#[test]
fn task_inside_block_quote() {
    golden(
        "> - [ ] quoted @due(x)\n>   more #q $m$\n> > - [x] deeper !low",
        r#########"quote "> - [ ] quoted @due(x)\n>   more #q $m$\n> > - [x] deeper !low"
  list "- [ ] quoted @due(x)\n>   more #q $m$\n"
    item d0 "-" task=open "[ ]" "- [ ] quoted @due(x)\n>   more #q $m$\n"
      para "[ ] quoted @due(x)\n>   more #q $m$\n"
        ~ token "due" "x"
        ~ tag "q"
        ~ math "m"
  quote "> - [x] deeper !low"
    list "- [x] deeper !low"
      item d0 "-" task=done "[x]" "- [x] deeper !low"
        para "[x] deeper !low"
          ~ prio Low
"#########,
    );
}

#[test]
fn tags() {
    golden(
        "#1 a#b #a1 #1a #日本 #ü/x-y_z (#no) # #a.b #c,d ##e #2024-01 #_",
        r#########"para "#1 a#b #a1 #1a #日本 #ü/x-y_z (#no) # #a.b #c,d ##e #2024-01 #_"
  ~ tag "a1"
  ~ tag "1a"
  ~ tag "日本"
  ~ tag "ü/x-y_z"
  ~ tag "a"
  ~ tag "c"
"#########,
    );
    golden(
        "x #a\n#b\tc\u{3000}#d",
        r#########"para "x #a\n#b\tc\u{3000}#d"
  ~ tag "a"
  ~ tag "b"
  ~ tag "d"
"#########,
    );
}

#[test]
fn tags_not_in_urls_links_code_math_html() {
    golden(
        "http://x.com/#frag <http://a/#b> [#tag](x.md#y) `#c` $#m$ <b title=\"#h\">#in</b> <!-- #c --> \\#esc #yes",
        r#########"para "http://x.com/#frag <http://a/#b> [#tag](x.md#y) `#c` $#m$ <b title=\"#h\">#in</b> <!-- #c --> \\#esc #yes"
  ~ autolink "http://a/#b"
  ~ link "#tag" -> "x.md#y"
  ~ code "#c"
  ~ math "#m"
  ~ html "<b title=\"#h\">"
  ~ html "</b>"
  ~ html "<!-- #c -->"
  ~ tag "yes"
"#########,
    );
}

#[test]
fn link_destinations_and_titles() {
    golden(
        "[a](b\\)c) [d](<e>\"t\") [f](g \"t\\\"u\") [h](i (t(u))) [j](k \"t(u\") [l](m 't\\'n')",
        r#########"para "[a](b\\)c) [d](<e>\"t\") [f](g \"t\\\"u\") [h](i (t(u))) [j](k \"t(u\") [l](m 't\\'n')"
  ~ link "a" -> "b\\)c"
  ~ html "<e>"
  ~ link "f" -> "g" title "t\\\"u"
  ~ link "j" -> "k" title "t(u"
  ~ link "l" -> "m" title "t\\'n"
"#########,
    );
    let nested = |n: usize| format!("[a](x{}{})", "(".repeat(n), ")".repeat(n + 1));
    assert_eq!(parse(&nested(32)).blocks()[0].inlines.len(), 1);
    assert!(parse(&nested(33)).blocks()[0].inlines.is_empty());
}

#[test]
fn links() {
    golden(
        "[l](<../Projects/My Note.md>) [e](p \"t\") [f](p 't') [g](p (t)) [h]() [h2](<>) ![img](i.png) [i] (x) [j](a(b)c) [k](u\n\"t\")",
        r#########"para "[l](<../Projects/My Note.md>) [e](p \"t\") [f](p 't') [g](p (t)) [h]() [h2](<>) ![img](i.png) [i] (x) [j](a(b)c) [k](u\n\"t\")"
  ~ link "l" -> <>"../Projects/My Note.md"
  ~ link "e" -> "p" title "t"
  ~ link "f" -> "p" title "t"
  ~ link "g" -> "p" title "t"
  ~ link "h" -> ""
  ~ link "h2" -> <>""
  ~ image "img" -> "i.png"
  ~ link "j" -> "a(b)c"
  ~ link "k" -> "u" title "t"
"#########,
    );
}

#[test]
fn links_with_greater_than_in_path() {
    golden(
        "[a](<x\\>y.md>) [b](<x>y>) [c](x>y.md) [d](<a<b>) [e](<a\nb>)",
        r#########"para "[a](<x\\>y.md>) [b](<x>y>) [c](x>y.md) [d](<a<b>) [e](<a\nb>)"
  ~ link "a" -> <>"x\\>y.md"
  ~ html "<x>"
  ~ link "c" -> "x>y.md"
  ~ html "<b>"
  ~ html "<a\nb>"
"#########,
    );
}

#[test]
fn link_labels_hold_inlines_and_links_do_not_nest() {
    golden(
        "[$m$ #t](y) [a [b](c)](d) ![x [y](z)](w) [`]`](u) [not `a](b`)",
        r#########"para "[$m$ #t](y) [a [b](c)](d) ![x [y](z)](w) [`]`](u) [not `a](b`)"
  ~ link "$m$ #t" -> "y"
  ~ math "m"
  ~ tag "t"
  ~ link "b" -> "c"
  ~ image "x [y](z)" -> "w"
  ~ link "y" -> "z"
  ~ link "`]`" -> "u"
  ~ code "]"
  ~ code "a](b"
"#########,
    );
}

#[test]
fn link_labels_hold_tags_math_and_code() {
    golden(
        "[see #urgent and $x^2$](http://x) [**b** `c` <i>](u)",
        r#########"para "[see #urgent and $x^2$](http://x) [**b** `c` <i>](u)"
  ~ link "see #urgent and $x^2$" -> "http://x"
  ~ tag "urgent"
  ~ math "x^2"
  ~ link "**b** `c` <i>" -> "u"
  ~ code "c"
  ~ html "<i>"
"#########,
    );
}

#[test]
fn tokens_in_link_labels_follow_the_line() {
    golden(
        "- [ ] [call @due(2026-01-01) !high](u)\n- [plain @due(x) !high](v)\n",
        r#########"list "- [ ] [call @due(2026-01-01) !high](u)\n- [plain @due(x) !high](v)\n"
  item d0 "-" task=open "[ ]" "- [ ] [call @due(2026-01-01) !high](u)\n"
    para "[ ] [call @due(2026-01-01) !high](u)\n"
      ~ link "call @due(2026-01-01) !high" -> "u"
      ~ token "due" "2026-01-01"
      ~ prio High
  item d0 "-" "- [plain @due(x) !high](v)\n"
    para "[plain @due(x) !high](v)\n"
      ~ link "plain @due(x) !high" -> "v"
"#########,
    );
}

#[test]
fn inline_edge_cases() {
    golden(
        "# a#\n\nt\r\n$$\r\nx\r\n$$\r\n\r\n> [a](\n> )\n\n[a](b\\ c) <!----> <!--->",
        r#########"h1 "a#" "# a#\n"
para "t\r\n"
displaymath "\nx\n" "$$\r\nx\r\n$$\r\n"
quote "> [a](\n> )\n"
  para "[a](\n> )\n"
    ~ link "a" -> ""
para "[a](b\\ c) <!----> <!--->"
  ~ html "<!---->"
  ~ html "<!--->"
"#########,
    );
}

#[test]
fn inline_html_forms() {
    golden(
        "xx <h1> <my-el> </a > </1> <a/> <a  href=\"#x\" b='$y$' c=z d\n e> <a _x.1=1 :y> <a -z> <a b=> <![CDATA[ #c ]]> <!DOCTYPE #d> <!1> <? #p ?> <!-- #q --> <a b=\"open> #t",
        r#########"para "xx <h1> <my-el> </a > </1> <a/> <a  href=\"#x\" b='$y$' c=z d\n e> <a _x.1=1 :y> <a -z> <a b=> <![CDATA[ #c ]]> <!DOCTYPE #d> <!1> <? #p ?> <!-- #q --> <a b=\"open> #t"
  ~ html "<h1>"
  ~ html "<my-el>"
  ~ html "</a >"
  ~ html "<a/>"
  ~ html "<a  href=\"#x\" b='$y$' c=z d\n e>"
  ~ html "<a _x.1=1 :y>"
  ~ html "<![CDATA[ #c ]]>"
  ~ html "<!DOCTYPE #d>"
  ~ html "<? #p ?>"
  ~ html "<!-- #q -->"
  ~ tag "t"
"#########,
    );
}

#[test]
fn autolinks() {
    let long = "a".repeat(33);
    let max = "a".repeat(32);
    let text = format!(
        "<a:b> <ab:c> <x+y.z-w:p> <1ab:c> <http://a b> <http://a<b> <{long}:x> <{max}:y> <ab:\u{1}>"
    );
    let expected = format!(
        "para {text:?}\n  ~ autolink \"ab:c\"\n  ~ autolink \"x+y.z-w:p\"\n  ~ html \"<b>\"\n  ~ autolink \"{max}:y\"\n"
    );
    golden(&text, &expected);
}

#[test]
fn crlf_input() {
    golden(
        "a\r\nb $x$\r\n\r\n- [ ] t @due(1) #c\r\n```\r\ncode\r\n```\r\n",
        r#########"para "a\r\nb $x$\r\n"
  ~ math "x"
list "- [ ] t @due(1) #c\r\n"
  item d0 "-" task=open "[ ]" "- [ ] t @due(1) #c\r\n"
    para "[ ] t @due(1) #c\r\n"
      ~ token "due" "1"
      ~ tag "c"
fence info=- "code" "```\r\ncode\r\n```\r\n"
"#########,
    );
    let doc = parse("a\r\n\r\nb");
    assert_eq!(doc.gaps(), [Span::new(3, 5)]);
}

#[test]
fn html_blocks_and_link_definitions() {
    golden(
        "<div>\n$x$ #t\n</div>\n\n[a]: /u\n[b]: /v\n  \"t\"\npara #p",
        r#########"html "<div>\n$x$ #t\n</div>\n"
defs "[a]: /u\n[b]: /v\n  \"t\"\n"
para "para #p"
  ~ tag "p"
"#########,
    );
}

#[test]
fn unicode_spans_are_on_char_boundaries() {
    let text = "é #ü $α$ [日本](<日 本.md>)\n";
    golden(
        text,
        r#########"para "é #ü $α$ [日本](<日 本.md>)\n"
  ~ tag "ü"
  ~ math "α"
  ~ link "日本" -> <>"日 本.md"
"#########,
    );
    let doc = parse(text);
    let Inline::Tag { span, name, .. } = doc.blocks()[0].inlines[0].clone() else {
        panic!("expected tag");
    };
    assert_eq!((span, name), (Span::new(3, 6), Span::new(4, 6)));
}

#[test]
fn block_and_inline_ranges_are_exact() {
    let text = "- [x] a @due(d)\n";
    let doc = parse(text);
    let list = &doc.blocks()[0];
    assert_eq!(list.span, Span::new(0, 16));
    let item = &list.children[0];
    let BlockKind::ListItem(li) = &item.kind else {
        panic!("expected item");
    };
    assert_eq!(li.marker, Span::new(0, 1));
    assert_eq!(li.task.map(|t| t.checkbox), Some(Span::new(2, 5)));
    assert_eq!(
        item.children[0].inlines,
        [Inline::TaskToken {
            span: Span::new(8, 15),
            name: Span::new(9, 12),
            arg: Span::new(13, 14),
        }]
    );
    let text = "x $a$ $$b$$ `c`";
    let inlines = &parse(text).blocks()[0].inlines;
    assert_eq!(
        inlines,
        &[
            Inline::Math {
                span: Span::new(2, 5),
                content: one_line(3, 4),
                display: false
            },
            Inline::Math {
                span: Span::new(6, 11),
                content: one_line(8, 9),
                display: true
            },
            Inline::Code {
                span: Span::new(12, 15),
                content: one_line(13, 14)
            },
        ]
    );
    let doc = parse("## h ##\n");
    assert_eq!(
        doc.blocks()[0].kind,
        BlockKind::Heading {
            level: 2,
            content: one_line(3, 4)
        }
    );
    let doc = parse("x ![a](b)");
    assert_eq!(
        doc.blocks()[0].inlines,
        [Inline::Link {
            span: Span::new(2, 9),
            image: true,
            label: Span::new(4, 5),
            target: Span::new(7, 8),
            angle: false,
            title: None,
        }]
    );
    golden(
        "![a [b [c](d)] e](f)",
        r#########"para "![a [b [c](d)] e](f)"
  ~ image "a [b [c](d)] e" -> "f"
  ~ link "c" -> "d"
"#########,
    );
    golden(
        "[a [b] c](d) aaaaaaaa ]]> <![CDATA[ x ]]>",
        r#########"para "[a [b] c](d) aaaaaaaa ]]> <![CDATA[ x ]]>"
  ~ link "a [b] c" -> "d"
  ~ html "<![CDATA[ x ]]>"
"#########,
    );
    let doc = parse("[a](<b c> 't')");
    assert_eq!(
        doc.blocks()[0].inlines,
        [Inline::Link {
            span: Span::new(0, 14),
            image: false,
            label: Span::new(1, 2),
            target: Span::new(5, 8),
            angle: true,
            title: Some(Span::new(11, 12)),
        }]
    );
}

#[test]
fn reparse_rejects_inconsistent_edits() {
    let doc = parse("abc");
    let bad = strata_parse::Edit {
        start: 2,
        old_end: 1,
        new_end: 2,
    };
    assert!(strata_parse::reparse(&doc, "abc", bad).is_err());
    let wrong_len = strata_parse::Edit {
        start: 0,
        old_end: 1,
        new_end: 1,
    };
    assert!(strata_parse::reparse(&doc, "abcd", wrong_len).is_err());
    let past_end = strata_parse::Edit {
        start: 0,
        old_end: 4,
        new_end: 5,
    };
    let err = strata_parse::reparse(&doc, "abcd", past_end).unwrap_err();
    assert_eq!(err.previous_len, 3);
    assert!(err.to_string().contains("3-byte"));
}

#[test]
fn reparse_handles_block_boundary_changes() {
    let cases: &[(&str, usize, usize, &str)] = &[
        ("a\n\nb\n\nc\n", 0, 0, "```\n"),
        ("a\n\nb\n\nc\n", 3, 3, "$$\n"),
        ("$$\na\n\nb\n$$\nc\n", 0, 2, ""),
        ("x\n---\ntags: [a]\n---\nbody", 0, 2, ""),
        ("---\ntags: [a]\n---\nbody", 0, 1, ""),
        ("---\ntags: [a]\n---\nbody", 9, 9, "b, "),
        ("---\ntags: [a]\nbody\n\nmore", 24, 24, "\n---\n"),
        ("[a]: /u\n\n2) x\n", 8, 9, ""),
        ("p\n\n---\n", 1, 2, ""),
        ("- a\n\nb\n", 5, 5, "  "),
        ("> q\n\nlazy\n", 3, 5, ""),
        ("```\na\n```\n\nb\n", 8, 9, ""),
        ("$$\na\n$$\n\n$$\nb\n$$\n", 6, 8, ""),
        ("$$\n#\n$$@", 5, 6, ""),
        ("$$ a $$ b\n\nc $$", 7, 9, ""),
        ("[a]: /u\n\"t\"\n\nx", 7, 8, ""),
        ("---\ntags: [a]\n---\nbody", 10, 11, "b"),
        ("[a]: /u\n2) x\n\ny\n", 14, 15, "Y"),
        ("[a]: /u\n2) x\n", 0, 7, "# h"),
        ("[x]: /u\na\n# h\n", 10, 12, ""),
        ("[x]: /u\n[y]: /v\na\n# h\n", 18, 20, ""),
    ];
    for &(text, start, end, insert) in cases {
        support::check_incremental(text, start, end, insert).unwrap();
    }
}

#[test]
fn reparse_reuses_blocks_after_the_edit() {
    let text = "# a\n\npara one\n\npara two\n\n- [ ] t\n";
    let doc = parse(text);
    let new = "# a\n\npara ONE!\n\npara two\n\n- [ ] t\n";
    let edit = strata_parse::Edit {
        start: 10,
        old_end: 13,
        new_end: 14,
    };
    let re = strata_parse::reparse(&doc, new, edit).unwrap();
    assert_eq!(re.document, parse(new));
    assert_eq!(re.document.blocks().last().unwrap().span, Span::new(26, 34));
    assert_eq!(re.region, Span::new(5, 15));
}

#[test]
fn reparse_reuses_the_block_that_starts_right_at_the_edit_end() {
    let old = "a\n\nb\n\nc\n";
    let new = "a\n\nz\n\nb\n\nc\n";
    let edit = strata_parse::Edit {
        start: 3,
        old_end: 3,
        new_end: 6,
    };
    let re = strata_parse::reparse(&parse(old), new, edit).unwrap();
    assert_eq!(re.document, parse(new));
    assert!(re.region.end <= edit.new_end, "{:?}", re.region);
}

#[test]
fn reparse_after_link_definitions_keeps_the_paragraph_they_open() {
    let old = "[x]: /u\na\n# h\n";
    let new = "[x]: /u\na\nh\n";
    let edit = strata_parse::Edit {
        start: 10,
        old_end: 12,
        new_end: 10,
    };
    let re = strata_parse::reparse(&parse(old), new, edit).unwrap();
    assert_eq!(re.document, parse(new));
    let spans: Vec<Span> = re.document.blocks().iter().map(|b| b.span).collect();
    assert_eq!(spans, [Span::new(0, 8), Span::new(8, 12)]);
    assert_eq!(re.region, Span::new(0, 12));
}

#[test]
fn reparse_rebuilds_only_the_blocks_around_a_local_edit() {
    let text: String = (0..4000).map(|i| format!("para {i} $x$ #t\n\n")).collect();
    let doc = parse(&text);
    let before = text.find("para 2000 ").unwrap();
    let at = text.find("para 2000 ").unwrap() + 5;
    let new = format!("{}X{}", &text[..at], &text[at..]);
    let edit = strata_parse::Edit {
        start: at,
        old_end: at,
        new_end: at + 1,
    };
    let re = strata_parse::reparse(&doc, &new, edit).unwrap();
    assert_eq!(re.document, parse(&new));
    let rebuilt = new.find("para 2001 ").unwrap() - 1;
    assert_eq!(re.region, Span::new(before, rebuilt));
}

#[test]
fn reparse_stays_local_after_frontmatter_and_between_adjacent_blocks() {
    let paragraphs: String = (0..2000).map(|i| format!("para {i}\n\n")).collect();
    let headings: String = (0..2000).map(|i| format!("# h {i}\n")).collect();
    let cases = [
        format!("---\ntags: [a]\n---\n{paragraphs}"),
        headings.clone(),
        format!("---\ntags: [a]\n---\n{headings}"),
    ];
    for text in cases {
        let doc = parse(&text);
        let at = text.len() / 2;
        let at = (at..text.len())
            .find(|&i| text.as_bytes()[i] == b'\n')
            .unwrap();
        let new = format!("{}X{}", &text[..at], &text[at..]);
        let edit = strata_parse::Edit {
            start: at,
            old_end: at,
            new_end: at + 1,
        };
        let re = strata_parse::reparse(&doc, &new, edit).unwrap();
        assert_eq!(re.document, parse(&new));
        assert!(
            re.region.start + 40 >= at && re.region.end <= at + 40,
            "rebuilt {:?} for an edit at {at}",
            re.region
        );
    }
}

fn one_line(start: usize, end: usize) -> Content {
    Content {
        span: Span::new(start, end),
        lines: vec![Span::new(start, end)],
    }
}

fn parse_on_small_stack(text: String) {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            let doc = strata_parse::parse(&text);
            support::check_invariants(&text, &doc).unwrap_or_else(|e| panic!("{e}"));
        })
        .expect("the test thread starts")
        .join()
        .expect("the parse does not overflow the small stack");
}

#[test]
fn nesting_beyond_the_limit_becomes_one_marked_block() {
    let text = format!("{} x #t\n\npara", ">".repeat(strata_parse::MAX_NESTING + 5));
    let doc = strata_parse::parse(&text);
    support::check_invariants(&text, &doc).unwrap();
    let mut node = &doc.blocks()[0];
    let mut quotes = 0;
    while node.kind == strata_parse::BlockKind::BlockQuote {
        quotes += 1;
        node = &node.children[0];
    }
    assert_eq!(quotes, strata_parse::MAX_NESTING);
    assert_eq!(node.kind, strata_parse::BlockKind::NestingLimit);
    assert_eq!(node.span.slice(&text), Some(">>>>> x #t\n"));
    assert!(node.children.is_empty() && node.inlines.is_empty());
    assert_eq!(doc.blocks()[1].kind, strata_parse::BlockKind::Paragraph);

    let prefix = ">".repeat(strata_parse::MAX_NESTING);
    let hidden = format!("{prefix}>> - a\n{prefix}>>   ***\n{prefix}>> b $x$\n");
    let text = format!("{hidden}\nafter #t\n");
    let doc = strata_parse::parse(&text);
    support::check_invariants(&text, &doc).unwrap();
    assert_eq!(doc.blocks().len(), 2);
    let mut node = &doc.blocks()[0];
    for _ in 0..strata_parse::MAX_NESTING {
        assert_eq!(node.kind, strata_parse::BlockKind::BlockQuote);
        assert_eq!(node.children.len(), 1);
        node = &node.children[0];
    }
    assert_eq!(node.kind, strata_parse::BlockKind::NestingLimit);
    assert_eq!(
        node.span,
        Span::new(strata_parse::MAX_NESTING, hidden.len())
    );
    assert!(node.children.is_empty() && node.inlines.is_empty());
    assert_eq!(
        support::render(&text, &doc).lines().last(),
        Some("  ~ tag \"t\"")
    );

    let at_limit = format!("{} x", ">".repeat(strata_parse::MAX_NESTING - 1));
    let doc = strata_parse::parse(&at_limit);
    let mut node = &doc.blocks()[0];
    while let Some(child) = node.children.first() {
        node = child;
    }
    assert_eq!(node.kind, strata_parse::BlockKind::Paragraph);
}

#[test]
fn deeply_nested_block_quotes() {
    parse_on_small_stack(">".repeat(100_000));
}

#[test]
fn deeply_nested_lists() {
    let mut text = String::new();
    for depth in 0..1_000 {
        text.push_str(&"  ".repeat(depth));
        text.push_str("- a\n");
    }
    parse_on_small_stack(text);
}

#[test]
fn many_unclosed_openers() {
    parse_on_small_stack("[".repeat(100_000) + &"(".repeat(1000));
    parse_on_small_stack("$a ".repeat(50_000));
    parse_on_small_stack("<!-- ".repeat(50_000));
    parse_on_small_stack("`a ``b ".repeat(50_000));
    parse_on_small_stack("- [ ] @due(".repeat(10_000));
    parse_on_small_stack("*".repeat(100_000));
}

#[test]
fn frontmatter_with_deep_yaml() {
    parse_on_small_stack(format!("---\n{}\n---\nx", "[".repeat(100_000)));
    parse_on_small_stack(format!("---\ntags: {}\n---\nx", "- ".repeat(50_000)));
}

fn first_content(blocks: &[strata_parse::Block]) -> Option<Content> {
    blocks.iter().find_map(|b| {
        support::contents(b)
            .first()
            .map(|c| (*c).clone())
            .or_else(|| first_content(&b.children))
    })
}

type ContentCase = (&'static str, &'static str, &'static [(usize, usize)]);

#[test]
fn content_lines_exclude_container_prefixes() {
    let cases: &[ContentCase] = &[
        (
            "> $$\n> a+b\n> $$\n",
            "\na+b\n",
            &[(4, 4), (7, 10), (13, 13)],
        ),
        ("> $a\n> b$\n", "a\nb", &[(3, 4), (7, 8)]),
        ("> `a\n> b`\n", "a\nb", &[(3, 4), (7, 8)]),
        (
            "- $$\n  x = 1\n  $$\n",
            "\nx = 1\n",
            &[(4, 4), (7, 12), (15, 15)],
        ),
        (
            "- > $$\n  > y\n  > $$\n",
            "\ny\n",
            &[(6, 6), (11, 12), (17, 17)],
        ),
        ("- > $y\n  > z$\n", "y\nz", &[(5, 6), (11, 12)]),
        (
            "> $$\r\n> a\r\n> $$\r\n",
            "\na\n",
            &[(4, 4), (8, 9), (13, 13)],
        ),
        ("> $a\r\n> b$\r\n", "a\nb", &[(3, 4), (8, 9)]),
        ("> a\n> b\n> ---\n", "a\nb", &[(2, 3), (6, 7)]),
        ("> ```\n> a\n>  b\n> ```\n", "a\n b", &[(8, 9), (12, 14)]),
        ("$$\nx\n$$\n", "\nx\n", &[(2, 2), (3, 4), (5, 5)]),
        (
            ">     code a\n>     code b\n",
            "code a\ncode b",
            &[(6, 12), (19, 25)],
        ),
        (
            "-     a\n\n      b\n",
            "a\n\nb",
            &[(6, 7), (8, 8), (15, 16)],
        ),
        ("- > \t a\n  > \t b\n", " a\n b", &[(5, 7), (13, 15)]),
        (
            "    a\r\n\r\n      b\r\n",
            "a\n\n  b",
            &[(4, 5), (8, 8), (13, 16)],
        ),
        ("\ta\n  \tb\n", "a\nb", &[(1, 2), (6, 7)]),
        (">\t\tx\n>\t\ty\n", "x\ny", &[(3, 4), (8, 9)]),
        ("- a\n\n  \t  b\n", "b", &[(10, 11)]),
    ];
    for &(text, joined, lines) in cases {
        let doc = parse(text);
        let content = first_content(&doc.blocks()).unwrap_or_else(|| panic!("{text:?}"));
        assert_eq!(content.text(text).as_deref(), Some(joined), "{text:?}");
        let expected: Vec<Span> = lines.iter().map(|&(a, b)| Span::new(a, b)).collect();
        assert_eq!(content.lines, expected, "{text:?}");
        check(text);
    }
}

fn code_block_spans(blocks: &[strata_parse::Block], out: &mut Vec<Span>) {
    for b in blocks {
        if matches!(
            b.kind,
            BlockKind::FencedCode { .. } | BlockKind::IndentedCode { .. }
        ) {
            out.push(b.span);
        }
        code_block_spans(&b.children, out);
    }
}

#[test]
fn code_block_spans_end_after_their_last_line_ending_in_every_container() {
    let cases: &[(&str, &[(usize, usize)])] = &[
        ("```rust\nfn x\n```\nz", &[(0, 17)]),
        ("> ```rust\n> fn x\n> ```\nz", &[(2, 23)]),
        ("> ~~~\n> a\n> ~~~\r\nz", &[(2, 17)]),
        ("- ```\n  a\n  ```\nz", &[(2, 16)]),
        ("- > ```\n  > a\n  > ```\n\nz", &[(4, 22)]),
        ("> ```\n> a\n> ```", &[(2, 15)]),
        ("> ```\n> a\n", &[(2, 10)]),
        ("```rust\n> fn x\n>   y\n> ```", &[(0, 26)]),
        ("    a\nz", &[(0, 6)]),
        (">     a\n>     b\nz", &[(6, 16)]),
    ];
    for &(text, expected) in cases {
        let mut spans = Vec::new();
        code_block_spans(&parse(text).blocks(), &mut spans);
        let expected: Vec<Span> = expected.iter().map(|&(a, b)| Span::new(a, b)).collect();
        assert_eq!(spans, expected, "{text:?}");
        check(text);
    }
}

fn tag_names(text: &str) -> Vec<(String, Span)> {
    parse(text)
        .blocks()
        .iter()
        .flat_map(|b| b.inlines.clone())
        .filter_map(|i| match i {
            Inline::Tag {
                name, normalized, ..
            } => Some((normalized, name)),
            _ => None,
        })
        .collect()
}

#[test]
fn tag_characters_follow_the_unicode_ruling() {
    let names = |text: &str| -> Vec<String> { tag_names(text).into_iter().map(|t| t.0).collect() };
    assert!(names("#1 #- #_ #/ #2024 #2024-01 #_-/ #\u{301}").is_empty());
    assert_eq!(names("#a1 #1a #_a #a-b/c_d"), ["a1", "1a", "_a", "a-b/c_d"]);
    assert_eq!(names("#日本 #ü #Ωμέγα #кот"), ["日本", "ü", "Ωμέγα", "кот"]);
    assert_eq!(
        names("#a\u{663}\u{664} #\u{915}\u{93f}"),
        ["a\u{663}\u{664}", "\u{915}\u{93f}"]
    );
    assert_eq!(names("#a\u{b2} #a\u{2167}b #a.b #a!"), ["a", "a", "a", "a"]);
    assert_eq!(names("#\u{2167}"), Vec::<String>::new());
}

#[test]
fn tag_names_are_nfc_while_spans_cover_source_bytes() {
    let nfd = "#cafe\u{301} x";
    let nfc = "#caf\u{e9} x";
    let decomposed = tag_names(nfd);
    let composed = tag_names(nfc);
    assert_eq!(decomposed[0].0, "caf\u{e9}");
    assert_eq!(decomposed[0].0, composed[0].0);
    assert_eq!(decomposed[0].1, Span::new(1, 7));
    assert_eq!(&nfd[1..7], "cafe\u{301}");
    assert_eq!(composed[0].1, Span::new(1, 6));
    let fm = parse("---\ntags: [\"cafe\u{301}\", caf\u{e9}]\n---\n");
    let BlockKind::Frontmatter(fm) = &fm.blocks()[0].kind else {
        panic!("expected frontmatter");
    };
    assert_eq!(fm.tags, ["caf\u{e9}", "caf\u{e9}"]);
}

#[test]
fn yaml_diagnostics_point_into_the_document() {
    let text = "---\ntitle: é\nb: c: d\n---\nbody\n";
    let message = &parse(text).diagnostics[0].message;
    assert!(message.ends_with("at byte 18 line 3 column 5"), "{message}");
    assert_eq!(&text[18..19], ":");
    let text = "---\r\n\r\na: [\r\n---\r\n";
    let message = &parse(text).diagnostics[0].message;
    assert!(message.ends_with("at byte 13 line 4 column 1"), "{message}");
}

#[test]
fn frontmatter_appears_and_disappears_through_edits_below_the_first_line() {
    let open = "---\ntags: a\n\nbody\n\n- x\n";
    let closed = "---\ntags: a\n---\nbody\n\n- x\n";
    support::check_incremental(open, 11, 12, "\n---\n").unwrap();
    support::check_incremental(closed, 11, 16, "\n\n").unwrap();
    let longer = format!("{open}more\n");
    support::check_incremental(&longer, longer.len(), longer.len(), "---\n").unwrap();
    assert!(matches!(
        parse(closed).blocks()[0].kind,
        BlockKind::Frontmatter(_)
    ));
}
