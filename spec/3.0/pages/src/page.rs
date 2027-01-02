//! One page: finds its blocks, fills them, and hands the rest to the rules about words.
use crate::sources::Sources;
use crate::{prose, render};
use pulldown_cmark::{Event, Options, Parser, Tag, TagEnd};
use std::path::Path;

/// On a page that has it, everything that is not words is in a block.
pub const CONVERTED: &str = "<!-- converted -->";
const END: &str = "<!-- end -->";
const KINDS: [&str; 4] = ["stmt", "code", "out", "table"];

pub struct Page {
    pub text: String,
    pub converted: bool,
    pub errors: Vec<String>,
    pub said: prose::Said,
}

pub fn options() -> Options { Options::ENABLE_TABLES | Options::ENABLE_MATH | Options::ENABLE_STRIKETHROUGH }

pub fn is_converted(file: &Path) -> bool {
    std::fs::read_to_string(file).is_ok_and(|t| t.lines().any(|l| l == CONVERTED))
}

/// The kind and the argument of `<!-- kind argument -->`.
fn marker(comment: &str) -> Option<(&str, &str)> {
    let inner = comment.trim().strip_prefix("<!--")?.strip_suffix("-->")?.trim();
    let (kind, argument) = inner.split_once(' ').unwrap_or((inner, ""));
    KINDS.contains(&kind).then(|| (kind, argument.trim()))
}

pub fn fill(s: &Sources, file: &Path, text: &str) -> Page {
    let mut errors = vec![];
    let line = |at: usize| text[..at].matches('\n').count() + 1;
    // The comments that stand alone, in order, with where each line of them begins and ends.
    let (mut comments, mut depth) = (vec![], 0);
    for (event, range) in Parser::new_ext(text, options()).into_offset_iter() {
        match event {
            Event::Start(Tag::HtmlBlock) => depth += 1,
            Event::End(TagEnd::HtmlBlock) => depth -= 1,
            Event::Html(h) if depth > 0 && h.trim_start().starts_with("<!--") => comments.push((range, h.trim().to_owned())),
            Event::InlineHtml(h) if marker(&h).is_some() || &*h == END || &*h == CONVERTED => {
                errors.push(format!("line {}: `{h}` stands alone on its line, at the left margin", line(range.start)));
            }
            _ => {}
        }
    }
    let converted = comments.iter().any(|(_, c)| c == CONVERTED);
    let (mut out, mut words, mut done) = (String::new(), String::new(), 0);
    let mut i = 0;
    while i < comments.len() {
        let (range, comment) = &comments[i];
        i += 1;
        let Some((kind, argument)) = marker(comment) else {
            if comment == END {
                errors.push(format!("line {}: `{END}` closes no block", line(range.start)));
            } else if converted && comment != CONVERTED {
                errors.push(format!("line {}: `{comment}` is no kind of block", line(range.start)));
            }
            continue;
        };
        let before = &text[done..range.start];
        out += before;
        words += before;
        let filled = render::block(s, file, kind, argument, converted).unwrap_or_else(|e| {
            errors.push(format!("line {}: {comment}: {e}", line(range.start)));
            String::new()
        });
        out += &format!("{comment}\n\n{}\n\n{END}\n", filled.trim_end());
        // The same number of lines, so that a message names the line of the page; a blank one ends a paragraph.
        done = range.end;
        if let Some((end, _)) = comments.get(i).filter(|(_, c)| c == END) {
            done = end.end;
            i += 1;
        }
        words += &"\n".repeat(text[range.start..done].matches('\n').count().max(1));
    }
    out += &text[done..];
    words += &text[done..];
    let mut said = prose::Said::default();
    if converted {
        let engineering = !file.to_string_lossy().contains("/wiki/");
        let (found, counted) = prose::check(s, &words.replace(CONVERTED, ""), engineering);
        errors.extend(found);
        said = counted;
    }
    // A block that could not be filled leaves the page as it was.
    Page { text: if errors.is_empty() { out } else { text.to_owned() }, converted, errors, said }
}
