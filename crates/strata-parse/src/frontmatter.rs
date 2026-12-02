use yaml_rust2::parser::{Event, Parser};
use yaml_rust2::scanner::{ScanError, TScalarStyle};

use crate::lines::{content_end, line_start, lines, next_line_start};
use crate::model::{Block, BlockKind, Diagnostic, Frontmatter, Span};

fn is_delimiter(text: &str, line: usize) -> bool {
    let end = content_end(text, line);
    text[line..end].trim_end_matches([' ', '\t']) == "---"
}

pub(crate) fn locate(text: &str) -> Option<(Span, Span)> {
    locate_within(text, 0, text.len())
}

pub(crate) fn locate_within(text: &str, from: usize, to: usize) -> Option<(Span, Span)> {
    if !is_delimiter(text, 0) {
        return None;
    }
    let yaml_start = next_line_start(text, 0);
    if yaml_start == content_end(text, 0) {
        return None;
    }
    lines(text, yaml_start.max(line_start(text, from)), to)
        .find(|&(line, _)| is_delimiter(text, line))
        .map(|(line, next)| (Span::new(0, next), Span::new(yaml_start, line)))
}

pub(crate) fn block(text: &str, span: Span, yaml: Span) -> (Block, Option<Diagnostic>) {
    let (tags, aliases, diagnostic) = match extract(&text[yaml.start..yaml.end]) {
        Ok((tags, aliases)) => (tags, aliases, None),
        Err(error) => (
            Vec::new(),
            Vec::new(),
            Some(Diagnostic {
                span,
                message: describe(text, yaml, &error),
            }),
        ),
    };
    let block = Block {
        span,
        kind: BlockKind::Frontmatter(Frontmatter {
            yaml,
            tags,
            aliases,
        }),
        children: Vec::new(),
        inlines: Vec::new(),
    };
    (block, diagnostic)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Field {
    Tags,
    Aliases,
}

enum Value {
    Null,
    Text(String),
}

fn scalar(value: String, style: TScalarStyle) -> Value {
    let is_null = style == TScalarStyle::Plain
        && matches!(value.as_str(), "" | "~" | "null" | "Null" | "NULL");
    if is_null {
        Value::Null
    } else {
        Value::Text(value)
    }
}

#[derive(Default)]
struct Extractor {
    depth: usize,
    expect_key: bool,
    field: Option<Field>,
    collecting: Option<Field>,
    skip_from: Option<usize>,
    pending: Vec<String>,
    tags: Vec<String>,
    aliases: Vec<String>,
    documents: usize,
}

impl Extractor {
    fn finish_value(&mut self, field: Option<Field>, values: Vec<String>) {
        match field {
            Some(Field::Tags) => {
                self.tags = values
                    .iter()
                    .map(|t| t.strip_prefix('#').unwrap_or(t))
                    .filter(|t| !t.is_empty())
                    .map(crate::inline::normalize_tag)
                    .collect();
            }
            Some(Field::Aliases) => self.aliases = values,
            None => {}
        }
        self.expect_key = true;
    }

    fn on_root_mapping_entry(&mut self, event: Event) {
        if self.expect_key {
            self.field = match &event {
                Event::Scalar(key, ..) if key == "tags" => Some(Field::Tags),
                Event::Scalar(key, ..) if key == "aliases" => Some(Field::Aliases),
                _ => None,
            };
            if matches!(event, Event::SequenceStart(..) | Event::MappingStart(..)) {
                self.skip_from = Some(self.depth);
                self.depth += 1;
            }
            self.expect_key = false;
            return;
        }
        let field = self.field.take();
        match event {
            Event::Scalar(value, style, ..) => {
                let values = match scalar(value, style) {
                    Value::Null => Vec::new(),
                    Value::Text(text) if field == Some(Field::Tags) => text
                        .split(|c: char| c == ',' || c.is_whitespace())
                        .filter(|piece| !piece.is_empty())
                        .map(str::to_owned)
                        .collect(),
                    Value::Text(text) => vec![text],
                };
                self.finish_value(field, values);
            }
            Event::SequenceStart(..) if field.is_some() => {
                self.collecting = field;
                self.depth += 1;
            }
            Event::SequenceStart(..) | Event::MappingStart(..) => {
                self.skip_from = Some(self.depth);
                self.depth += 1;
                self.finish_value(field, Vec::new());
            }
            _ => self.finish_value(field, Vec::new()),
        }
    }

    fn on_event(&mut self, event: Event) {
        let entering = matches!(event, Event::SequenceStart(..) | Event::MappingStart(..));
        let leaving = matches!(event, Event::SequenceEnd | Event::MappingEnd);
        if let Some(from) = self.skip_from {
            if entering {
                self.depth += 1;
            } else if leaving {
                self.depth -= 1;
                if self.depth == from {
                    self.skip_from = None;
                }
            }
            return;
        }
        if let Some(field) = self.collecting {
            match event {
                Event::Scalar(value, style, ..) => {
                    if let Value::Text(text) = scalar(value, style) {
                        self.pending.push(text);
                    }
                }
                Event::SequenceStart(..) | Event::MappingStart(..) => {
                    self.skip_from = Some(self.depth);
                    self.depth += 1;
                }
                Event::SequenceEnd => {
                    self.depth -= 1;
                    self.collecting = None;
                    let values = std::mem::take(&mut self.pending);
                    self.finish_value(Some(field), values);
                }
                _ => {}
            }
            return;
        }
        match event {
            Event::DocumentStart => self.documents += 1,
            _ if self.documents != 1 => {}
            Event::MappingStart(..) if self.depth == 0 => {
                self.expect_key = true;
                self.depth = 1;
            }
            Event::SequenceStart(..) if self.depth == 0 => {
                self.skip_from = Some(0);
                self.depth = 1;
            }
            Event::MappingEnd if self.depth == 1 => self.depth = 0,
            event if self.depth == 1 => self.on_root_mapping_entry(event),
            _ => {}
        }
    }
}

fn describe(text: &str, yaml: Span, error: &ScanError) -> String {
    let mark = error.marker();
    let line = lines(text, yaml.start, yaml.end)
        .nth(mark.line().saturating_sub(1))
        .map_or(yaml.end, |(line, _)| line);
    let line_end = content_end(text, line).clamp(line, yaml.end.max(line));
    let byte = text[line..line_end]
        .char_indices()
        .nth(mark.col())
        .map_or(line_end, |(offset, _)| line + offset);
    let line_number = lines(text, 0, line).count() + 1;
    let column = text[line..byte].chars().count() + 1;
    format!(
        "invalid YAML frontmatter: {} at byte {byte} line {line_number} column {column}",
        error.info()
    )
}

fn extract(yaml: &str) -> Result<(Vec<String>, Vec<String>), ScanError> {
    let mut parser = Parser::new_from_str(yaml);
    let mut extractor = Extractor::default();
    loop {
        let (event, _) = parser.next_token()?;
        if event == Event::StreamEnd {
            break;
        }
        extractor.on_event(event);
    }
    Ok((extractor.tags, extractor.aliases))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ok(yaml: &str) -> (Vec<String>, Vec<String>) {
        extract(yaml).unwrap()
    }

    #[test]
    fn locate_requires_byte_zero_and_closing_line() {
        assert_eq!(
            locate("---\na: 1\n---\nx"),
            Some((Span::new(0, 13), Span::new(4, 9)))
        );
        assert_eq!(
            locate("---\n---\n"),
            Some((Span::new(0, 8), Span::new(4, 4)))
        );
        assert_eq!(
            locate("--- \t\r\na\r\n---  \r\nb"),
            Some((Span::new(0, 17), Span::new(7, 10)))
        );
        assert_eq!(
            locate("---\na\n---"),
            Some((Span::new(0, 9), Span::new(4, 6)))
        );
        assert_eq!(locate(" ---\na\n---\n"), None);
        assert_eq!(locate("\n---\na\n---\n"), None);
        assert_eq!(locate("---\na\n"), None);
        assert_eq!(locate("---"), None);
        assert_eq!(locate("----\na\n---\n"), None);
        assert_eq!(locate("---\na\n ---\n"), None);
        assert_eq!(
            locate("---\na\n---x\n---\n"),
            Some((Span::new(0, 15), Span::new(4, 11)))
        );
    }

    #[test]
    fn scalar_flow_and_block_lists() {
        assert_eq!(
            ok("tags: a\naliases: B c"),
            (vec!["a".into()], vec!["B c".into()])
        );
        assert_eq!(
            ok("tags: [a, '#b', \"c\"]"),
            (vec!["a".into(), "b".into(), "c".into()], vec![])
        );
        assert_eq!(
            ok("tags:\n  - '#x/y'\n  - z\naliases:\n- One\n- Two"),
            (
                vec!["x/y".into(), "z".into()],
                vec!["One".into(), "Two".into()]
            )
        );
    }

    #[test]
    fn scalar_tags_split_on_commas_and_whitespace() {
        let tags = |yaml: &str| ok(yaml).0;
        assert_eq!(tags("tags: a, b"), ["a", "b"]);
        assert_eq!(tags("tags: a b"), ["a", "b"]);
        assert_eq!(tags("tags: '#a,#b,, c\t#d'"), ["a", "b", "c", "d"]);
        assert_eq!(tags("tags: \"x,\"\naliases: p, q"), ["x"]);
        assert_eq!(ok("tags: x\naliases: p, q").1, ["p, q"]);
        assert_eq!(tags("tags: '#'"), Vec::<String>::new());
        assert_eq!(tags("tags: '# a'"), ["a"]);
        assert_eq!(tags("tags: ', ,'"), Vec::<String>::new());
        assert_eq!(tags("tags: [a b, 'c,d']"), ["a b", "c,d"]);
        assert_eq!(tags("tags:\n  - a b\n  - '#c, d'"), ["a b", "c, d"]);
        assert_eq!(tags("tags: cafe\u{301}"), ["caf\u{e9}"]);
    }

    #[test]
    fn nulls_nesting_and_other_keys() {
        assert_eq!(ok("tags:\naliases: ~"), (vec![], vec![]));
        assert_eq!(
            ok("tags: [null, a, \"null\", [x], {k: v}, b]"),
            (vec!["a".into(), "null".into(), "b".into()], vec![])
        );
        assert_eq!(
            ok("other: {tags: [no]}\ntags: [yes]"),
            (vec!["yes".into()], vec![])
        );
        assert_eq!(ok("tags: {a: b}\naliases: [x]"), (vec![], vec!["x".into()]));
        assert_eq!(ok("nested:\n  tags: [no]\n"), (vec![], vec![]));
        assert_eq!(ok("- tags\n- [x]"), (vec![], vec![]));
        assert_eq!(ok("just text"), (vec![], vec![]));
        assert_eq!(ok(""), (vec![], vec![]));
        assert_eq!(
            ok("tags: 2024\naliases: [1.5, true]"),
            (vec!["2024".into()], vec!["1.5".into(), "true".into()])
        );
        assert_eq!(ok("tags: '#'\n"), (vec![], vec![]));
        assert_eq!(ok("tags: [a]\ntags: [b]"), (vec!["b".into()], vec![]));
        assert_eq!(ok("[k]: v\ntags: [t]"), (vec!["t".into()], vec![]));
        assert_eq!(ok("aliases: [a]\nother: b"), (vec![], vec!["a".into()]));
        assert_eq!(
            ok("tags: [t]\nother: [tags, x]"),
            (vec!["t".into()], vec![])
        );
        assert_eq!(
            ok("tags: [a]\n...\ntags: [b]\n"),
            (vec!["a".into()], vec![])
        );
        assert_eq!(ok("- x\n...\ntags: [b]\n"), (vec![], vec![]));
        assert_eq!(ok("- tags: [x]\n  aliases: [y]"), (vec![], vec![]));
        assert_eq!(ok("other: [x]\ntags: [t]"), (vec!["t".into()], vec![]));
        assert_eq!(
            ok("other: [[a], {b: c}]\naliases: [z]"),
            (vec![], vec!["z".into()])
        );
        assert_eq!(ok("? [k]\n: v\ntags: [t]"), (vec!["t".into()], vec![]));
    }

    #[test]
    fn invalid_yaml_is_an_error() {
        assert!(extract("tags: [a").is_err());
        assert!(extract("a: b: c").is_err());
        assert!(extract("tags: \"x").is_err());
        assert!(extract(&"[".repeat(100_000)).is_err());
    }
}
