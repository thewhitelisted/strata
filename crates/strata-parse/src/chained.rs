use crate::differential::FRAGMENTS;
use crate::{Document, Edit, parse, reparse};

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

fn flags(doc: &Document) -> Vec<(usize, bool)> {
    doc.blocks.iter().map(|b| (b.start, b.resume)).collect()
}

fn boundary(text: &str, at: usize) -> usize {
    (0..=at.min(text.len()))
        .rev()
        .find(|&i| text.is_char_boundary(i))
        .unwrap_or(0)
}

const INSERTS: &[&str] = &[
    "",
    "a",
    "\n",
    "\n\n",
    "$$",
    "$$\n",
    "```\n",
    "> ",
    "- ",
    "1. ",
    "# ",
    "---\n",
    "[x]: /u\n",
    "    ",
    "\t",
    "<div>\n",
    "\r\n",
    "é",
    "===\n",
    "\"t\"\n",
];

#[test]
fn chains_of_random_edits_reparse_like_a_full_parse_with_the_same_checkpoints() {
    let mut rng = Rng(0x0dd_ba11_cafe_f00d);
    let mut edits = 0;
    for _ in 0..400 {
        let mut text: String = (0..rng.below(60))
            .map(|_| FRAGMENTS[rng.below(FRAGMENTS.len())])
            .collect();
        let mut doc = parse(&text);
        for _ in 0..25 {
            let a = boundary(&text, rng.below(text.len() + 1));
            let b = boundary(&text, (a + rng.below(6)).min(text.len()));
            let insert = INSERTS[rng.below(INSERTS.len())];
            let new = format!("{}{insert}{}", &text[..a], &text[b..]);
            let edit = Edit {
                start: a,
                old_end: b,
                new_end: a + insert.len(),
            };
            let re = reparse(&doc, &new, edit).expect("the edit matches both texts");
            let full = parse(&new);
            assert_eq!(re.document, full, "{text:?} -> {new:?}");
            assert_eq!(flags(&re.document), flags(&full), "{text:?} -> {new:?}");
            text = new;
            doc = re.document;
            edits += 1;
        }
    }
    assert_eq!(edits, 10_000);
}
