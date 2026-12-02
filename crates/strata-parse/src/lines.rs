fn is_eol(b: u8) -> bool {
    b == b'\n' || b == b'\r'
}

pub(crate) fn line_start(text: &str, pos: usize) -> usize {
    let bytes = text.as_bytes();
    let mut end = pos.min(bytes.len());
    if end > 0 && end < bytes.len() && bytes[end] == b'\n' && bytes[end - 1] == b'\r' {
        end -= 1;
    }
    bytes[..end]
        .iter()
        .rposition(|&b| is_eol(b))
        .map_or(0, |i| i + 1)
}

pub(crate) fn content_end(text: &str, pos: usize) -> usize {
    let bytes = text.as_bytes();
    let from = line_start(text, pos);
    bytes[from..]
        .iter()
        .position(|&b| is_eol(b))
        .map_or(bytes.len(), |i| from + i)
}

pub(crate) fn next_line_start(text: &str, pos: usize) -> usize {
    let bytes = text.as_bytes();
    let end = content_end(text, pos);
    match bytes.get(end) {
        Some(b'\r') if bytes.get(end + 1) == Some(&b'\n') => end + 2,
        Some(_) => end + 1,
        None => end,
    }
}

#[cfg(test)]
pub(crate) fn is_blank(line: &str) -> bool {
    line.bytes().all(|b| b == b' ' || b == b'\t' || is_eol(b))
}

pub(crate) fn lines(
    text: &str,
    start: usize,
    end: usize,
) -> impl Iterator<Item = (usize, usize)> + '_ {
    let mut pos = start;
    std::iter::from_fn(move || {
        if pos >= end {
            return None;
        }
        let line = pos;
        pos = next_line_start(text, pos).min(end);
        Some((line, pos))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn line_start_handles_all_terminators() {
        let t = "ab\ncd\r\nef\rgh";
        assert_eq!(line_start(t, 0), 0);
        assert_eq!(line_start(t, 2), 0);
        assert_eq!(line_start(t, 3), 3);
        assert_eq!(line_start(t, 5), 3);
        assert_eq!(line_start(t, 6), 3);
        assert_eq!(line_start(t, 7), 7);
        assert_eq!(line_start(t, 9), 7);
        assert_eq!(line_start(t, 10), 10);
        assert_eq!(line_start(t, 12), 10);
    }

    #[test]
    fn content_end_and_next_line_start() {
        let t = "ab\ncd\r\nef\rgh";
        assert_eq!(content_end(t, 0), 2);
        assert_eq!(content_end(t, 2), 2);
        assert_eq!(next_line_start(t, 2), 3);
        assert_eq!(content_end(t, 6), 5);
        assert_eq!(next_line_start(t, 5), 7);
        assert_eq!(next_line_start(t, 6), 7);
        assert_eq!(next_line_start(t, 9), 10);
        assert_eq!(next_line_start(t, 11), 12);
        assert_eq!(next_line_start("", 0), 0);
    }

    #[test]
    fn lines_cover_range() {
        let t = "a\n\nb\r\nc";
        let got: Vec<_> = lines(t, 0, t.len()).collect();
        assert_eq!(got, [(0, 2), (2, 3), (3, 6), (6, 7)]);
        assert!(is_blank(" \t\r\n"));
        assert!(!is_blank(" x"));
    }
}
