//! The rules about the words of a converted page: no formula, and nothing stronger than its status row.
use crate::page::options;
use crate::sources::Sources;
use pulldown_cmark::{CodeBlockKind, Event, Parser, Tag, TagEnd};

/// A sentence with one of these names a statement, and every statement it names is proved.
const THEOREM: [&str; 8] =
    ["theorem", "theorems", "lemma", "lemmas", "corollary", "corollaries", "proposition", "propositions"];
/// With one of these, a statement that the sentence names is proved.
const PROVED: [&str; 3] = ["proved", "proven", "proves"];
/// With this, it is proved or argued.
const ARGUED: &str = "argued";
const CODE: char = '\u{1}';

pub fn check(s: &Sources, words: &str, engineering: bool) -> Vec<String> {
    let mut errors = vec![];
    let mut text = String::new();
    let mut started = 0;
    for (event, range) in Parser::new_ext(words, options()).into_offset_iter() {
        let line = words[..range.start].matches('\n').count() + 1;
        let mut red = |e: String| errors.push(format!("line {line}: {e}"));
        match event {
            Event::Start(Tag::CodeBlock(kind)) => {
                let language = match &kind {
                    CodeBlockKind::Fenced(l) => l.as_ref(),
                    CodeBlockKind::Indented => "",
                };
                if !(engineering && ["text", "toml", "sh"].contains(&language)) {
                    red("code outside a block; use `<!-- code .. -->`, `<!-- stmt .. -->` or `<!-- out .. -->`".into());
                }
            }
            Event::InlineMath(m) | Event::DisplayMath(m) => red(format!("a formula outside a block: {}", m.trim())),
            Event::Html(h) | Event::InlineHtml(h) if !h.trim().is_empty() => red(format!("HTML: {}", h.trim())),
            Event::Code(c) => {
                if let Some(f) = formula(&c, true) {
                    red(format!("a formula outside a block: `{c}` has {f}"));
                }
                text.extend([CODE, ' ']);
                text += &c;
                text.extend([' ', CODE]);
            }
            Event::Text(t) => {
                if let Some(f) = formula(&t, false) {
                    red(format!("a formula outside a block: {} has {f}", t.trim()));
                }
                text += &t;
            }
            Event::SoftBreak | Event::HardBreak => text.push(' '),
            // A row of a table is read as one sentence.
            Event::End(TagEnd::TableCell) => text += " | ",
            Event::Start(Tag::Paragraph | Tag::Heading { .. } | Tag::Item | Tag::TableRow | Tag::TableHead) => {
                // The words of a list item stand before the list below it.
                errors.extend(claims(s, &std::mem::take(&mut text), started));
                started = line;
            }
            Event::End(TagEnd::Paragraph | TagEnd::Heading(_) | TagEnd::Item | TagEnd::TableRow | TagEnd::TableHead) => {
                errors.extend(claims(s, &std::mem::take(&mut text), started));
            }
            _ => {}
        }
    }
    errors
}

/// The first sign that belongs to a formula and not to a sentence.
fn formula(text: &str, code: bool) -> Option<String> {
    let sign = text.chars().find(|c| {
        matches!(*c, '\u{2190}'..='\u{22ff}' | '\u{27c0}'..='\u{27ff}' | '\u{2900}'..='\u{2aff}'
            | '\u{2070}'..='\u{209f}' | '\u{1d400}'..='\u{1d7ff}' | '\u{0370}'..='\u{03ff}' | '¬' | '×' | '±' | '²' | '³')
    });
    let operators = [" = ", " == ", " != ", " <= ", " >= ", " => ", " -> ", " && ", " || ", " < ", " > ", ":="];
    let operator = operators.iter().find(|o| code && text.contains(**o));
    sign.map(|c| format!("`{c}`")).or(operator.map(|o| format!("`{}`", o.trim())))
}

fn claims(s: &Sources, text: &str, line: usize) -> Vec<String> {
    let mut errors = vec![];
    for sentence in sentences(text) {
        // Inside code a word is a name and no claim, and so is a claim word in quotes.
        let (mut plain, mut all) = (vec![], vec![]);
        for (n, part) in sentence.split(CODE).enumerate() {
            let inside_code = n % 2 == 1;
            for word in part.split(|c: char| !(c.is_alphanumeric() || ".'-–\"“”".contains(c))) {
                let quoted = word.starts_with(['"', '“']) && word.trim_end_matches(['.', ',']).ends_with(['"', '”']);
                let word = word.trim_matches(['"', '“', '”', '.', '-', '–']);
                if word.is_empty() {
                    continue;
                }
                if !inside_code && !quoted {
                    plain.push(word.to_lowercase());
                }
                all.push(word);
            }
        }
        let says = |words: &[&str]| plain.iter().map(String::as_str).find(|w| words.contains(w)).map(str::to_owned);
        let (theorem, proved, argued) = (says(&THEOREM), says(&PROVED), says(&[ARGUED]));
        let Some(claim) = theorem.clone().or(proved.clone()).or(argued) else { continue };
        let named = labels(s, &all);
        let quote = sentence.replace(CODE, "`").replace("` ", "`").replace(" `", "`");
        if theorem.is_some() && named.is_empty() {
            errors.push(format!("line {line}: \"{claim}\" names no statement: {}", quote.trim()));
        }
        for label in named {
            let Some(row) = s.row(&label) else {
                errors.push(format!("line {line}: \"{claim}\" of {label}, which has no row in status/"));
                continue;
            };
            let allowed = row.status == "proved" || (theorem.is_none() && proved.is_none() && row.status == "argued");
            if !allowed {
                errors.push(format!("line {line}: \"{claim}\" of {label}, and its row says {}", row.status));
            }
        }
    }
    errors
}

/// The labels among the words, each range (`V1 to V6`, `V1–V6`) in full, and whatever only looks like a label.
fn labels(s: &Sources, words: &[&str]) -> Vec<String> {
    let numbered = |w: &str| -> Option<(String, usize)> {
        let at = w.find(|c: char| c.is_ascii_digit())?;
        let (letters, digits) = w.split_at(at);
        let fine = !letters.is_empty() && letters.len() <= 2 && letters.chars().all(|c| c.is_ascii_uppercase());
        fine.then(|| digits.parse().ok()).flatten().map(|n| (letters.to_owned(), n))
    };
    let mut found: Vec<String> = vec![];
    let mut words: Vec<&str> = words.iter().flat_map(|w| {
        // A dash between two labels is a range.
        match w.split_once('–') {
            Some((a, b)) => vec![a, "to", b],
            None => vec![*w],
        }
    }).collect();
    words.dedup();
    for (i, w) in words.iter().enumerate() {
        if s.row(w).is_some() || numbered(w).is_some() {
            found.push((*w).to_owned());
        }
        if (*w == "to" || *w == "through") && i > 0 && i + 1 < words.len() {
            if let (Some((a, from)), Some((b, to))) = (numbered(words[i - 1]), numbered(words[i + 1])) {
                if a == b {
                    found.extend((from + 1..to).map(|n| format!("{a}{n}")));
                }
            }
        }
    }
    found.sort();
    found.dedup();
    found
}

fn sentences(text: &str) -> Vec<&str> {
    let (mut all, mut from, mut code) = (vec![], 0, false);
    let chars: Vec<(usize, char)> = text.char_indices().collect();
    for (i, &(at, c)) in chars.iter().enumerate() {
        code ^= c == CODE;
        let ends = !code && matches!(c, '.' | '?' | '!') && chars.get(i + 1).is_none_or(|n| n.1.is_whitespace());
        if ends {
            all.push(&text[from..=at]);
            from = at + c.len_utf8();
        }
    }
    all.push(&text[from..]);
    all
}
