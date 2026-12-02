pub fn realistic_note(bytes: usize) -> String {
    let mut text = String::from("---\ntags: [research, ml]\naliases: [Notes]\n---\n");
    let mut i = 0usize;
    while text.len() < bytes {
        let unit = match i % 9 {
            0 => format!("# Section {i} #topic{}\n\n", i % 7),
            1 => format!(
                "Paragraph {i} with $x_{i}^2$ inline math, a [link](<notes/Note {i}.md>) and #tag{}.\nIt wraps onto a second line with `code {i}` and **bold** text.\n\n",
                i % 13
            ),
            2 => format!(
                "- [ ] Task {i} @due(2026-12-{:02}) !high #work\n- [x] Done {i} @sched(2026-11-01)\n  - nested note {i}\n  - [-] cancelled {i}\n\n",
                i % 28 + 1
            ),
            3 => format!(
                "$$\n\\begin{{aligned}}\na_{i} &= b + c \\\\\n- d &= e\n\\end{{aligned}}\n$$\n\n"
            ),
            4 => format!("> Quote {i} with $y$ and a lazy\ncontinuation line.\n> > nested {i}\n\n"),
            5 => format!("```rust\nfn f{i}() -> u32 {{\n    {i}\n}}\n```\n\n"),
            6 => format!("1. First {i}\n2. Second {i}\n\n   Loose paragraph {i}.\n3. Third\n\n"),
            7 => format!("[ref{i}]: /url/{i} \"Title {i}\"\n\nSetext {i}\n---\n\n"),
            _ => format!("Text before math {i}\n$$\nx = {i}\n$$\n\n***\n\n"),
        };
        text.push_str(&unit);
        i += 1;
    }
    text
}
