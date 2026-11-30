//! What a proof file mentions (#94): the names it writes, without comments
//! and plain strings, and the namespaces it has in scope.
//!
//! A bare name binds a longer declaration only when the namespace dropped
//! from it is in scope in the file; a name written after a `.` whose left
//! side is not a namespace of the translation is field notation, which
//! resolves through a type this scanner does not know, so it binds every
//! declaration it is a suffix of. A file this scanner cannot read with
//! confidence (it defines notation, macros or syntax, exports names, renames
//! on `open`, interpolates strings, leaves a comment or string open, or
//! continues an `open` on the next line) keeps the broad rule it replaces.
//!
//! Trusted, not proved: a lexer of Lean source (tested), checked on every
//! recording run by the audit's `uses` report ([`super::inputs::Index::unbound_uses`]).

use std::collections::BTreeSet;

/// A name a proof file writes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Token {
    /// The dotted name, without leading or trailing dots.
    pub name: String,
    /// Whether a `.` came right before it, with no name on its left
    /// (`(e).f`, `|>.f`, `.f`): field notation or a constructor name.
    pub field: bool,
}

/// A proof file read for mentions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Scanned {
    /// Names in order of appearance, comments and plain strings removed.
    pub tokens: Vec<Token>,
    /// Namespaces the file opens or declares, and each dotted prefix.
    pub scope: BTreeSet<String>,
    /// Whether the file defeats the narrowed rule.
    pub broad: bool,
}

/// Words that make a file's names unreadable without Lean: they add
/// notation, rename or re-export names.
const BROADENING: &[&str] = &[
    "export",
    "renaming",
    "notation",
    "notation3",
    "macro",
    "macro_rules",
    "syntax",
    "elab",
    "elab_rules",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "declare_syntax_cat",
];

/// `text` without comments and plain string literals (each replaced by one
/// space, newlines kept). `None` when a comment or string is not closed;
/// the flag says an interpolated or raw string was met.
fn strip(text: &str) -> Option<(String, bool)> {
    let c: Vec<char> = text.chars().collect();
    let at = |i: usize| c.get(i).copied();
    let mut out = String::with_capacity(text.len());
    let mut odd = false;
    let mut i = 0usize;
    while let Some(ch) = at(i) {
        let next = i.saturating_add(1);
        if ch == '-' && at(next) == Some('-') {
            // To the end of the line, whose newline stays; always forward.
            let end = (i..c.len())
                .find(|k| c.get(*k) == Some(&'\n'))
                .unwrap_or(c.len());
            i = end.max(next);
            out.push(' ');
        } else if ch == '/' && at(next) == Some('-') {
            let mut depth = 1usize;
            i = i.saturating_add(2);
            while depth > 0 {
                match (at(i)?, at(i.saturating_add(1))) {
                    ('/', Some('-')) => {
                        depth = depth.saturating_add(1);
                        i = i.saturating_add(2);
                    }
                    ('-', Some('/')) => {
                        depth = depth.saturating_sub(1);
                        i = i.saturating_add(2);
                    }
                    (x, _) => {
                        if x == '\n' {
                            out.push('\n');
                        }
                        i = i.saturating_add(1);
                    }
                }
            }
            out.push(' ');
        } else if ch == '"' {
            let before = i.checked_sub(1).and_then(at);
            odd = odd || matches!(before, Some('!' | '#' | 'r'));
            i = next;
            loop {
                match at(i)? {
                    '\\' => i = i.saturating_add(2),
                    '"' => {
                        i = i.saturating_add(1);
                        break;
                    }
                    x => {
                        if x == '\n' {
                            out.push('\n');
                        }
                        i = i.saturating_add(1);
                    }
                }
            }
            out.push(' ');
        } else if ch == '\''
            && !i
                .checked_sub(1)
                .and_then(at)
                .is_some_and(|p| p.is_alphanumeric() || p == '_' || p == '\'')
            && let Some(len) = char_literal(&c, i)
        {
            // A literal is at least one character long.
            i = i.saturating_add(len.max(1));
            out.push(' ');
        } else {
            out.push(ch);
            i = next;
        }
    }
    Some((out, odd))
}

/// `text` without comments and plain strings, or `None` when one is not
/// closed.
pub(super) fn code(text: &str) -> Option<String> {
    strip(text).map(|(code, _)| code)
}

/// The length of a character literal (`'a'`, `'"'`, `'\n'`, `'\''`) opening
/// at `i`, if there is one.
fn char_literal(c: &[char], i: usize) -> Option<usize> {
    let at = |k: usize| i.checked_add(k).and_then(|j| c.get(j)).copied();
    match (at(1)?, at(2)?) {
        ('\\', _) => (at(3)? == '\'').then_some(4),
        (x, '\'') if x != '\'' => Some(3),
        _ => None,
    }
}

/// One lexeme of stripped code.
enum Lex {
    Name(Token),
    Newline { indented_next: bool },
    Symbol(char),
}

fn is_name_char(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | '\'' | '.')
}

/// Names and the line structure of stripped code.
fn lex(code: &str) -> Vec<Lex> {
    let lines: Vec<&str> = code.lines().collect();
    let mut out = Vec::new();
    for (n, line) in lines.iter().enumerate() {
        let chars: Vec<char> = line.chars().collect();
        let mut i = 0usize;
        while let Some(&c) = chars.get(i) {
            if is_name_char(c) {
                let start = i;
                while chars.get(i).copied().is_some_and(is_name_char) {
                    i = i.saturating_add(1);
                }
                let word: String = chars.get(start..i).unwrap_or(&[]).iter().collect();
                let name = word.trim_matches('.');
                if !name.is_empty() {
                    out.push(Lex::Name(Token {
                        name: name.to_owned(),
                        field: word.starts_with('.'),
                    }));
                }
            } else {
                if !c.is_whitespace() {
                    out.push(Lex::Symbol(c));
                }
                i = i.saturating_add(1);
            }
        }
        let indented_next = lines
            .get(n.saturating_add(1))
            .is_some_and(|l| l.starts_with([' ', '\t']) && !l.trim().is_empty());
        out.push(Lex::Newline { indented_next });
    }
    out
}

/// Whether the `syntax` command whose keyword was just read declares an
/// attribute (`syntax ... : attr`): it adds a name an `@[...]` can use, not
/// one that resolves to a declaration.
fn declares_attribute(lexemes: &[Lex], from: usize) -> bool {
    let line: Vec<&Lex> = lexemes
        .iter()
        .skip(from)
        .take_while(|l| !matches!(l, Lex::Newline { .. }))
        .collect();
    matches!(
        line.as_slice(),
        [.., Lex::Symbol(':'), Lex::Name(Token { name, field: false })] if name == "attr"
    )
}

/// `name` and each of its dotted prefixes.
fn with_prefixes(name: &str, into: &mut BTreeSet<String>) {
    let mut rest = name;
    loop {
        into.insert(rest.to_owned());
        match rest.rsplit_once('.') {
            Some((prefix, _)) => rest = prefix,
            None => break,
        }
    }
}

/// Read `text` as a proof file.
pub(super) fn scan(text: &str) -> Scanned {
    let Some((code, odd)) = strip(text) else {
        return Scanned {
            tokens: Vec::new(),
            scope: BTreeSet::new(),
            broad: true,
        };
    };
    let lexemes = lex(&code);
    let mut broad = odd;
    let mut scope = BTreeSet::new();
    let mut tokens = Vec::new();
    let mut i = 0usize;
    while let Some(lexeme) = lexemes.get(i) {
        i = i.saturating_add(1);
        let Lex::Name(token) = lexeme else {
            continue;
        };
        broad = broad
            || BROADENING.contains(&token.name.as_str())
                && !(token.name == "syntax" && declares_attribute(&lexemes, i));
        if !token.field && (token.name == "open" || token.name == "namespace") {
            // The names that follow on the line.
            let mut j = i;
            while let Some(next) = lexemes.get(j) {
                match next {
                    Lex::Name(t) if matches!(t.name.as_str(), "in" | "hiding" | "renaming") => {
                        break;
                    }
                    Lex::Name(t) if t.name == "scoped" => {}
                    Lex::Name(t) => with_prefixes(&t.name, &mut scope),
                    Lex::Symbol(_) => break,
                    Lex::Newline { indented_next } => {
                        // A list continued on an indented line: not read.
                        broad = broad || *indented_next && token.name == "open";
                        break;
                    }
                }
                j = j.saturating_add(1);
            }
        }
        tokens.push(token.clone());
    }
    Scanned {
        tokens,
        scope,
        broad,
    }
}

/// Whether a dropped namespace `prefix` is in `scope`: opened or declared
/// as a namespace, with or without the crate's own namespace in front.
pub(super) fn in_scope(scope: &BTreeSet<String>, prefix: &str) -> bool {
    let tail = format!(".{prefix}");
    scope.iter().any(|n| n == prefix || n.ends_with(&tail))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(text: &str) -> Vec<String> {
        scan(text)
            .tokens
            .into_iter()
            .map(|t| {
                if t.field {
                    format!(".{}", t.name)
                } else {
                    t.name
                }
            })
            .collect()
    }

    #[test]
    fn comments_and_plain_strings_are_skipped() {
        let text = "-- line f\n/- block f /- nested g -/ h -/ theorem t := by\n  simp \"s f\" '\"' x'\n  /-- doc k -/\n";
        let n = names(text);
        assert_eq!(n, vec!["theorem", "t", "by", "simp", "x'"]);
        assert!(!scan(text).broad);
    }

    #[test]
    fn an_open_comment_or_string_is_read_broadly() {
        assert!(scan("/- never closed f").broad);
        assert!(scan("def x := \"never closed").broad);
        assert!(scan("def x := s!\"{y}\"").broad);
    }

    #[test]
    fn scope_is_opens_and_namespaces_with_prefixes() {
        let s = scan("open Aeneas sub_kernel.helpers (f g)\nopen a.b in\nnamespace Proofs.G\n");
        let want: BTreeSet<String> = [
            "Aeneas",
            "sub_kernel.helpers",
            "sub_kernel",
            "a.b",
            "a",
            "Proofs.G",
            "Proofs",
        ]
        .iter()
        .map(|s| (*s).to_owned())
        .collect();
        assert_eq!(s.scope, want);
        assert!(in_scope(&s.scope, "helpers"));
        assert!(in_scope(&s.scope, "b"));
        assert!(!in_scope(&s.scope, "other"));
        assert!(!s.broad);
    }

    #[test]
    fn field_notation_keeps_its_leading_dot() {
        assert_eq!(
            names("(e).val x |>.run .none"),
            vec!["e", ".val", "x", ".run", ".none"]
        );
    }

    #[test]
    fn features_the_scanner_cannot_read_make_a_file_broad() {
        for text in [
            "export Foo (f)",
            "open Foo renaming f → g",
            "notation \"x\" => f",
            "macro \"m\" : tactic => `(tactic| simp)",
            "syntax \"s\" : term",
            "syntax \"s\" : tactic",
            "elab \"e\" : term => pure x",
            "open Foo Bar\n  Baz\n",
        ] {
            assert!(scan(text).broad, "{text}");
        }
        assert!(!scan("open Foo in\ntheorem t : True := trivial\n").broad);
        // An attribute adds no name that resolves to a declaration.
        assert!(
            !scan("syntax (name := tauten_assumption) \"tauten_assumption \" str : attr\n").broad
        );
    }
    #[test]
    fn single_dashes_and_slashes_are_code() {
        assert_eq!(names("a - b / c -- d"), vec!["a", "b", "c"]);
        assert_eq!(names("x /- y -/ z"), vec!["x", "z"]);
        assert_eq!(names("x/-y-/z"), vec!["x", "z"]);
        // A comment's end that is not an end: `-` then `x`.
        assert_eq!(names("/- a - b / c -/ d"), vec!["d"]);
        // A block comment keeps the lines that follow it apart.
        assert_eq!(scan("open A\n/- c\n-/\nopen B\n").scope.len(), 2);
    }

    #[test]
    fn strings_and_character_literals_end_where_they_end() {
        assert_eq!(names("a \"x \\\" y\" b"), vec!["a", "b"]);
        assert_eq!(names("a \"x\ny\" b"), vec!["a", "b"]);
        assert_eq!(names("a '\\n' b '\\'' c 'x' d"), vec!["a", "b", "c", "d"]);
        // A prime on a name is not the start of a character literal.
        assert_eq!(names("f' x' \"s\" g"), vec!["f'", "x'", "g"]);
        assert!(scan("def x := r\"a\"").broad);
        assert!(scan("def x := r#\"a\"#").broad);
        assert!(scan("def x := m!\"a {b}\"").broad);
        assert!(!scan("def x := \"a\"").broad);
    }

    #[test]
    fn names_lose_their_dots_at_the_ends_only() {
        assert_eq!(
            names("Foo. a.b.c .d..e x."),
            vec!["Foo", "a.b.c", ".d..e", "x"]
        );
        let t = scan(".d ..");
        assert!(t.tokens.first().is_some_and(|t| t.field && t.name == "d"));
        assert_eq!(t.tokens.len(), 1);
    }

    #[test]
    fn open_reads_the_names_up_to_what_ends_it() {
        let scope = |t: &str| -> Vec<String> { scan(t).scope.into_iter().collect() };
        assert_eq!(scope("open A B in\nrfl"), vec!["A", "B"]);
        assert_eq!(scope("open A hiding f"), vec!["A"]);
        assert_eq!(scope("open scoped A"), vec!["A"]);
        assert_eq!(scope("open A (f g)"), vec!["A"]);
        assert_eq!(scope("open A\ntheorem t"), vec!["A"]);
        assert_eq!(scope("namespace A.B\n  theorem t"), vec!["A", "A.B"]);
        // A continued `open` is not read; a continued `namespace` is not one.
        assert!(scan("open A\n  B").broad);
        assert!(!scan("namespace A\n  theorem t").broad);
        assert!(!scan("open A\n\ntheorem t").broad);
        // A name that merely contains the word is no command.
        assert_eq!(scope("reopen A\nopening B\nx.open C"), Vec::<String>::new());
    }

    #[test]
    fn attribute_syntax_is_the_only_syntax_that_does_not_broaden() {
        assert!(!scan("syntax \"a\" : attr\n").broad);
        assert!(scan("syntax \"a\" : attr_x\n").broad);
        assert!(scan("syntax \"a\" attr\n").broad);
        assert!(scan("syntax \"a\" : attr\nsyntax \"b\" : term\n").broad);
        assert!(scan("x.syntax").tokens.iter().all(|t| t.name != "open"));
    }

    #[test]
    fn a_namespace_is_in_scope_whole_or_after_a_dot() {
        let scope: BTreeSet<String> = ["sub_kernel.helpers".to_owned()].into();
        assert!(in_scope(&scope, "sub_kernel.helpers"));
        assert!(in_scope(&scope, "helpers"));
        assert!(!in_scope(&scope, "elpers"));
        assert!(!in_scope(&scope, "sub_kernel"));
        assert!(!in_scope(&BTreeSet::new(), "helpers"));
    }
    #[test]
    fn comment_and_prime_edge_cases() {
        let scope = |t: &str| -> Vec<String> { scan(t).scope.into_iter().collect() };
        // A comment on the line of an `open` does not end the line.
        assert_eq!(scope("open A /- c -/ B"), vec!["A", "B"]);
        // A prime after a letter or underscore is part of the name, whatever follows.
        assert_eq!(names("x'y' z"), vec!["x'y'", "z"]);
        assert_eq!(names("_'a' z"), vec!["_'a'", "z"]);
        // Three quotes in a row are no character literal.
        assert_eq!(names("a ''' b"), vec!["a", "'''", "b"]);
        // A character literal is skipped whole, and a line comment ends at its newline.
        assert_eq!(names("a 'x' b -- c\nd"), vec!["a", "b", "d"]);
    }
}
