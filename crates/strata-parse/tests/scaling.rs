use std::time::{Duration, Instant};

use strata_parse::{BlockKind, Edit, Span, parse, reparse};

struct Shape {
    unit: &'static str,
    count: usize,
    parse_ms: u64,
    reparse_ms: u64,
    rebuilt_bytes: usize,
}

const SHAPES: &[Shape] = &[
    Shape {
        unit: "- $$\n  x = 1\n  $$\n",
        count: 4_000,
        parse_ms: 150,
        reparse_ms: 150,
        rebuilt_bytes: 72_001,
    },
    Shape {
        unit: "> $$\n> x = 1\n> $$\n>\n",
        count: 4_000,
        parse_ms: 150,
        reparse_ms: 150,
        rebuilt_bytes: 80_001,
    },
    Shape {
        unit: "> $$\n",
        count: 20_000,
        parse_ms: 150,
        reparse_ms: 150,
        rebuilt_bytes: 100_001,
    },
    Shape {
        unit: "$$\nx = 1\n$$\n",
        count: 8_000,
        parse_ms: 100,
        reparse_ms: 50,
        rebuilt_bytes: 64,
    },
    Shape {
        unit: "- $$\n",
        count: 4_000,
        parse_ms: 60,
        reparse_ms: 60,
        rebuilt_bytes: 20_001,
    },
    Shape {
        unit: "- $$\n\n",
        count: 4_000,
        parse_ms: 60,
        reparse_ms: 60,
        rebuilt_bytes: 24_001,
    },
    Shape {
        unit: "1. $$\n   x\n",
        count: 4_000,
        parse_ms: 80,
        reparse_ms: 80,
        rebuilt_bytes: 44_001,
    },
    Shape {
        unit: "- - $$\n",
        count: 4_000,
        parse_ms: 80,
        reparse_ms: 80,
        rebuilt_bytes: 28_001,
    },
    Shape {
        unit: "- > $$\n",
        count: 4_000,
        parse_ms: 80,
        reparse_ms: 80,
        rebuilt_bytes: 28_001,
    },
    Shape {
        unit: "> - $$\n",
        count: 4_000,
        parse_ms: 80,
        reparse_ms: 80,
        rebuilt_bytes: 28_001,
    },
    Shape {
        unit: "> $$\nx\n",
        count: 4_000,
        parse_ms: 60,
        reparse_ms: 60,
        rebuilt_bytes: 64,
    },
    Shape {
        unit: "> $$\n- x\n",
        count: 4_000,
        parse_ms: 60,
        reparse_ms: 60,
        rebuilt_bytes: 64,
    },
    Shape {
        unit: "$$\n===\n",
        count: 4_000,
        parse_ms: 60,
        reparse_ms: 50,
        rebuilt_bytes: 64,
    },
    Shape {
        unit: "$$\n",
        count: 333_333,
        parse_ms: 600,
        reparse_ms: 50,
        rebuilt_bytes: 64,
    },
    Shape {
        unit: "[a](b) [",
        count: 125_000,
        parse_ms: 250,
        reparse_ms: 250,
        rebuilt_bytes: 1_000_001,
    },
    Shape {
        unit: "[a](b) [\n",
        count: 100_000,
        parse_ms: 250,
        reparse_ms: 250,
        rebuilt_bytes: 900_001,
    },
];

fn best_of_three<T>(mut run: impl FnMut() -> T) -> (T, Duration) {
    let mut best = Duration::MAX;
    let mut out = None;
    for _ in 0..3 {
        let started = Instant::now();
        let value = run();
        best = best.min(started.elapsed());
        out = Some(value);
    }
    (out.expect("the loop runs three times"), best)
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "timing bounds hold for release builds only"
)]
fn dense_shapes_parse_and_reparse_within_bounds() {
    let mut failures = Vec::new();
    for shape in SHAPES {
        let unit = shape.unit;
        let text = unit.repeat(shape.count);
        let (doc, parse_time) = best_of_three(|| parse(&text));
        let middle = text.len() / 2;
        let at = (middle..text.len())
            .find(|&i| text.as_bytes()[i] == b'\n')
            .unwrap_or(middle);
        let new = format!("{} {}", &text[..at], &text[at..]);
        let edit = Edit {
            start: at,
            old_end: at,
            new_end: at + 1,
        };
        let (re, reparse_time) = best_of_three(|| reparse(&doc, &new, edit).unwrap());
        assert_eq!(re.document, parse(&new), "{unit:?}");
        println!(
            "{unit:?} x{} ({} bytes): parse {parse_time:?}, one-space reparse {reparse_time:?}, rebuilt {:?}",
            shape.count,
            text.len(),
            re.region
        );
        if re.region.end - re.region.start > shape.rebuilt_bytes {
            failures.push(format!(
                "{unit:?}: rebuilt {:?}, bound {} bytes",
                re.region, shape.rebuilt_bytes
            ));
        }
        if parse_time > Duration::from_millis(shape.parse_ms) {
            failures.push(format!(
                "{unit:?}: parse took {parse_time:?}, bound {} ms",
                shape.parse_ms
            ));
        }
        if reparse_time > Duration::from_millis(shape.reparse_ms) {
            failures.push(format!(
                "{unit:?}: reparse took {reparse_time:?}, bound {} ms",
                shape.reparse_ms
            ));
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "timing bounds hold for release builds only"
)]
fn a_capped_staircase_past_the_exact_budget_stops_in_bounded_time() {
    let mut text = String::from("a\n\n");
    for k in 0..31 {
        text.push_str(&format!("{}- a\n", "  ".repeat(k)));
    }
    let line = format!("{}- $$\n", "  ".repeat(31));
    while text.len() < 430_000 {
        text.push_str(&line);
    }
    let (doc, took) = best_of_three(|| parse(&text));
    println!("capped staircase ({} bytes): parse {took:?}", text.len());
    let blocks = doc.blocks();
    assert_eq!(blocks.len(), 2);
    assert_eq!(blocks[0].kind, BlockKind::Paragraph);
    assert_eq!(blocks[1].kind, BlockKind::Unrendered);
    assert_eq!(blocks[1].span, Span::new(3, text.len()));
    assert!(took < Duration::from_secs(3), "took {took:?}");
}
