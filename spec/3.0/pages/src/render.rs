//! What goes into a block, and STATUS.md.
use crate::formats::called;
use crate::prose::Said;
use crate::witness;
use crate::sources::{Sources, Status, Table, files, lean_names, stem};
use quote::ToTokens;
use std::fmt::Write as _;
use std::path::Path;
use syn::spanned::Spanned;

pub fn block(s: &Sources, page: &Path, kind: &str, argument: &str, converted: bool) -> Result<String, String> {
    match kind {
        "stmt" => statement(s, argument, converted),
        "code" => {
            let (path, name) = argument.split_once('#').ok_or("it is `<!-- code PATH#ITEM -->`")?;
            Ok(fence("rust", &item(s, path, name)?))
        }
        "out" => Ok(fence("text", &s.output(argument)?.join("\n"))),
        "table" => table(s, page, argument),
        _ => unreachable!("page.rs knows the kinds"),
    }
}

fn fence(language: &str, text: &str) -> String {
    let mut ticks = "```".to_owned();
    while text.contains(&ticks) {
        ticks.push('`');
    }
    format!("{ticks}{language}\n{}\n{ticks}", text.trim_end())
}

fn statement(s: &Sources, label: &str, converted: bool) -> Result<String, String> {
    let row = s.row(label).ok_or_else(|| format!("`{label}` has no row in status/"))?;
    let word = match called(&row.status) {
        Some(w) => w,
        None if converted => return Err(format!("`{label}` is refuted: remove the statement, or repair it")),
        None => "refuted",
    };
    let mut out = format!("**{label}** ({word}). {}\n", linked(&row.note));
    for source in &row.source {
        match source.split_once(':') {
            Some(("lean", name)) => {
                let d = s.lean.get(name).ok_or_else(|| format!("no Lean declaration `{name}`"))?;
                let _ = write!(out, "\n{}\n", fence("lean", &d.text));
            }
            Some(("code", place)) => {
                let (path, name) = place.split_once('#').ok_or("code:PATH#ITEM")?;
                let _ = write!(out, "\n{}\n", fence("rust", &item(s, path, name)?));
            }
            Some(("run", name)) => {
                let _ = write!(out, "\n{}\n", fence("text", &s.output(name)?.join("\n")));
            }
            _ => {}
        }
    }
    for w in witness::by(s, row) {
        if let Some(name) = w.strip_prefix("case:") {
            if s.shapes.get(name).is_none_or(|x| x.case.iter().all(|c| c.lacks.is_some())) {
                continue;
            }
            let _ = write!(out, "\nA case in which its hypotheses hold together: `{name}`.\n");
        } else if let Some((wrong, name)) = w.strip_prefix("rejects:").and_then(|p| p.split_once('=')) {
            let _ = write!(out, "\nIt rejects `{wrong}`: `{name}`.\n");
        }
    }
    let corpus: usize = row.source.iter().filter_map(|x| x.strip_prefix("attack:")).map(|n| s.attack(n).map_or(0, |a| a.len())).sum();
    if corpus > 0 {
        let _ = write!(out, "\nTried against {corpus} program{} of the corpus. This is no proof.\n", if corpus == 1 { "" } else { "s" });
    }
    Ok(out)
}

/// The issues that a text names, as links: a page of a repository or of a wiki does not make them by itself.
fn linked(text: &str) -> String {
    let mut parts = text.split('#');
    let mut out = parts.next().unwrap_or_default().to_owned();
    for part in parts {
        let (n, rest) = part.split_at(part.find(|c: char| !c.is_ascii_digit()).unwrap_or(part.len()));
        out += &if n.is_empty() { "#".into() } else { format!("[#{n}](https://github.com/tauten-dev/tauten/issues/{n})") };
        out += rest;
    }
    out
}

/// The source of one item, found by the Rust parser: `name`, `module::name`, `Type::method`, or `impl Trait for Type`.
pub fn item(s: &Sources, path: &str, name: &str) -> Result<String, String> {
    let file = s.inside(path)?;
    // Only what a build compiles: a file of a member of the sketch, or of a program of the corpus.
    let parts: Vec<&str> = path.split('/').collect();
    let package = match parts[..] {
        ["sketch", member, _, ..] => s.spec.join("sketch").join(member),
        ["attacks", "corpus", id, _, ..] => s.spec.join("attacks/corpus").join(id),
        _ => s.spec.join("none"),
    };
    if !package.join("Cargo.toml").exists() || !path.ends_with(".rs") {
        return Err(format!("{path} is in no package that the checks compile"));
    }
    let text = std::fs::read_to_string(file).map_err(|e| format!("{path}: {e}"))?;
    let parsed = syn::parse_file(&text).map_err(|e| format!("{path}: {e}"))?;
    let mut found = vec![];
    walk(&parsed.items, "", name, &mut found);
    match found[..] {
        [(from, to)] => Ok(dedent(&text.lines().skip(from - 1).take(to + 1 - from).collect::<Vec<_>>())),
        [] => Err(format!("{path} has no item `{name}`")),
        _ => Err(format!("{path} has {} items `{name}`", found.len())),
    }
}

fn walk(items: &[syn::Item], module: &str, wanted: &str, found: &mut Vec<(usize, usize)>) {
    let mut add = |name: String, node: &dyn ToTokens| {
        if format!("{module}{name}") == wanted {
            let span = node.to_token_stream().span();
            found.push((span.start().line, span.end().line));
        }
    };
    let text = |t: &dyn ToTokens| t.to_token_stream().to_string().replace(' ', "");
    let mut inner = vec![];
    for i in items {
        match i {
            syn::Item::Struct(x) => add(x.ident.to_string(), i),
            syn::Item::Enum(x) => add(x.ident.to_string(), i),
            syn::Item::Union(x) => add(x.ident.to_string(), i),
            syn::Item::Type(x) => add(x.ident.to_string(), i),
            syn::Item::Const(x) => add(x.ident.to_string(), i),
            syn::Item::Static(x) => add(x.ident.to_string(), i),
            syn::Item::Fn(x) => add(x.sig.ident.to_string(), i),
            syn::Item::Macro(x) => {
                if let Some(ident) = &x.ident {
                    add(ident.to_string(), i);
                }
            }
            syn::Item::Trait(x) => {
                add(x.ident.to_string(), i);
                for m in &x.items {
                    if let syn::TraitItem::Fn(f) = m {
                        add(format!("{}::{}", x.ident, f.sig.ident), m);
                    }
                }
            }
            syn::Item::Impl(x) => {
                let ty = text(&x.self_ty);
                let of = x.trait_.as_ref().map(|t| text(&t.1));
                add(of.map_or(format!("impl {ty}"), |t| format!("impl {t} for {ty}")), i);
                let plain = ty.split('<').next().unwrap_or_default();
                for m in &x.items {
                    if let syn::ImplItem::Fn(f) = m {
                        add(format!("{plain}::{}", f.sig.ident), m);
                    }
                }
            }
            syn::Item::Mod(x) => {
                add(x.ident.to_string(), i);
                if let Some((_, items)) = &x.content {
                    inner.push((format!("{module}{}::", x.ident), items));
                }
            }
            _ => {}
        }
    }
    for (module, items) in inner {
        walk(items, &module, wanted, found);
    }
}

fn dedent(lines: &[&str]) -> String {
    let margin = lines.iter().filter(|l| !l.trim().is_empty()).map(|l| l.len() - l.trim_start().len()).min().unwrap_or(0);
    lines.iter().map(|l| l.get(margin..).unwrap_or("").trim_end()).collect::<Vec<_>>().join("\n")
}

/// `status/`, one line a page; `status/PNN.tsv`; or any other table, with the columns to show after its name.
fn table(s: &Sources, page: &Path, argument: &str) -> Result<String, String> {
    if argument == "status/" {
        return Ok(summary(s, page));
    }
    let (file, columns) = argument.split_once(".tsv").ok_or("it is `<!-- table FILE.tsv [column, ..] -->` or `status/`")?;
    let text = std::fs::read_to_string(s.inside(&format!("{file}.tsv"))?).map_err(|e| format!("{file}.tsv: {e}"))?;
    if let Some(name) = file.strip_prefix("status/") {
        return Ok(rows(s, s.status.iter().filter(|r| r.page == name)));
    }
    let table = Table::parse(&text).map_err(|e| format!("{file}.tsv: {e}"))?;
    let wanted: Vec<&str> = match columns.trim() {
        "" => table.columns.iter().map(String::as_str).collect(),
        some => some.split(',').map(str::trim).collect(),
    };
    let at = |c: &&str| table.columns.iter().position(|x| x == c).ok_or_else(|| format!("{file}.tsv has no column `{c}`"));
    let places = wanted.iter().map(at).collect::<Result<Vec<_>, _>>()?;
    let mut out = head(&wanted);
    for row in &table.rows {
        out += &line(places.iter().map(|p| row[*p].clone()));
    }
    Ok(out)
}

fn head(columns: &[&str]) -> String {
    line(columns.iter().map(|c| (*c).to_owned())) + &"|---".repeat(columns.len()) + "|\n"
}

fn line(cells: impl Iterator<Item = String>) -> String {
    let escape = |c: String| {
        // Outside code, `<` would begin HTML. A bar ends a cell everywhere.
        let parts = c.split('`').enumerate().map(|(i, p)| if i % 2 == 0 { p.replace('<', "&lt;") } else { p.to_owned() });
        parts.collect::<Vec<_>>().join("`").replace('|', "\\|")
    };
    format!("| {} |\n", cells.map(escape).collect::<Vec<_>>().join(" | "))
}

fn rows<'a>(s: &Sources, rows: impl Iterator<Item = &'a Status>) -> String {
    let mut out = head(&["Label", "Status", "Statement", "Shown by"]);
    for r in rows {
        let shown: Vec<String> = r.source.iter().map(|x| match x.split_once(':') {
            Some(("attack", n)) => match (n.split_once('='), s.attack(n).map_or(0, |a| a.len())) {
                (Some((family, _)), count) => format!("{count} attacks `{family}-*`"),
                _ => format!("attack `{n}`"),
            },
            Some(("trusted", n)) => format!("trusted {n}"),
            Some((_, n)) => format!("`{n}`"),
            None => x.clone(),
        }).collect();
        let shown = if shown.is_empty() { "nothing".to_owned() } else { shown.join(", ") };
        out += &line([r.label.clone(), r.status.clone(), linked(&r.note), shown].into_iter());
    }
    out
}

const SHOWN: [&str; 6] = ["proved", "argued", "assumed", "defined", "open", "refuted"];

/// The first heading of a page.
fn title(s: &Sources, page: &str) -> (String, Option<std::path::PathBuf>) {
    let Some(file) = s.wiki(page) else { return (page.to_owned(), None) };
    let text = std::fs::read_to_string(file).unwrap_or_default();
    let title = text.lines().find_map(|l| l.strip_prefix("# ")).unwrap_or(page);
    let title = title.trim_start_matches("3.0 · ");
    let numbered = title.starts_with(|c: char| c.is_ascii_digit());
    (if numbered { title.to_owned() } else { format!("{} {title}", page.trim_start_matches('P').parse::<u8>().unwrap_or_default()) }, Some(file.clone()))
}

fn summary(s: &Sources, from: &Path) -> String {
    let mut columns = vec!["Page"];
    columns.extend(SHOWN);
    columns.push("converted");
    let mut out = head(&columns);
    let count = |page: Option<&str>| {
        SHOWN.map(|w| s.status.iter().filter(|r| r.status == w && page.is_none_or(|p| r.page == p)).count().to_string())
    };
    for file in files(&s.spec.join("status"), "tsv") {
        let page = stem(&file);
        let (title, wiki) = title(s, &page);
        let link = wiki.as_ref().map_or(title.clone(), |w| format!("[{title}]({})", relative(from, w)));
        let converted = if wiki.is_some_and(|w| crate::page::is_converted(&w)) { "yes" } else { "no" };
        out += &line([link].into_iter().chain(count(Some(&page))).chain([converted.to_owned()]));
    }
    out + &line(["all".to_owned()].into_iter().chain(count(None)).chain(["".to_owned()]))
}

/// A link from one file of the repository to another.
fn relative(from: &Path, to: &Path) -> String {
    let (from, to): (Vec<_>, Vec<_>) = (from.parent().expect("a file").components().collect(), to.components().collect());
    let same = from.iter().zip(&to).take_while(|(a, b)| a == b).count();
    let up = std::iter::repeat_n("..".to_owned(), from.len() - same);
    up.chain(to[same..].iter().map(|c| c.as_os_str().to_string_lossy().into_owned())).collect::<Vec<_>>().join("/")
}

/// How many rows of each page name what shows that they are not empty.
fn witnesses(s: &Sources) -> String {
    let mut out = String::from(
        "\n## Rows that are not empty\n\n\
         From `witness/`. A theorem with hypotheses says nothing where they cannot hold together, so a proved row that has any \
         names a case for each place where it says \"if\": one in which they hold, and one in which the conclusion fails without them. \
         The places are looked for before the conclusion, inside it, and in one definition that it uses; the fourth column counts the rows \
         that have more of them deeper down, which nobody asks for. A goal names a wrong implementation that it rejects.\n\n",
    );
    out += &head(&["Page", "proved, with hypotheses", "with every case", "more, deeper down", "predicates defined", "rejects something", "no goal"]);
    let counts = |page: Option<&str>| {
        let rows = || s.status.iter().filter(|r| page.is_none_or(|p| r.page == p));
        let conditional = rows().filter(|r| !witness::conditional(s, r).is_empty());
        let predicates = || rows().filter(|r| !witness::predicates(s, r).is_empty());
        let says = |what: &str| {
            predicates().filter(|r| witness::owed(s, r).is_none() && witness::by(s, r).iter().any(|w| w.starts_with(what))).count()
        };
        let with = conditional.clone().filter(|r| witness::owed(s, r).is_none()).count();
        [conditional.count(), with, rows().filter(|r| witness::deeper(s, r)).count(), predicates().count(), says("rejects:"), says("no-goal")].map(|n| n.to_string())
    };
    for file in files(&s.spec.join("status"), "tsv") {
        let page = stem(&file);
        out += &line([title(s, &page).0].into_iter().chain(counts(Some(&page))));
    }
    out + &line(["all".to_owned()].into_iter().chain(counts(None)))
}

/// How many sentences of each page say "every" or the like, and what they rest on.
fn sentences(s: &Sources, said: &[(std::path::PathBuf, Said)]) -> String {
    let mut out = String::from(
        "\n## Sentences that say every, all, no, never, always or only\n\n\
         Outside the sections of limits. On a wiki page each one names the rows it rests on, and has to say so where a row is open or \
         assumed; or it says that it promises nothing of the design; or that no row carries it, with an issue. The pages on the \
         engineering are counted and not compared. What a sentence means is not compared anywhere.\n\n",
    );
    out += &head(&["Page", "rests on rows", "promises nothing", "no row carries it", "not compared"]);
    let counts = |x: &[&Said]| {
        [x.iter().map(|x| x.on).sum::<usize>(), x.iter().map(|x| x.aside).sum(), x.iter().map(|x| x.owed.len()).sum(), x.iter().map(|x| x.untagged).sum()].map(|n| n.to_string())
    };
    for (file, x) in said {
        out += &line([s.name(file).trim_start_matches("docs/").to_owned()].into_iter().chain(counts(&[x])));
    }
    out + &line(["all".to_owned()].into_iter().chain(counts(&said.iter().map(|x| &x.1).collect::<Vec<_>>())))
}

pub fn status_page(s: &Sources, said: &[(std::path::PathBuf, Said)]) -> String {
    let mut out = String::from(
        "<!-- generated by pages/build.sh from status/, regress/ and lean/statements/; do not edit -->\n\
         # Status of the 3.0 design\n\n\
         One row for each statement of the pages in `docs/wiki/3.0/`. The pages may not say more than the row does.\n\n\
         | Status | Means | A page may call it |\n|---|---|---|\n\
         | proved | Lean's kernel accepted it, in `lean/`, with no axiom beyond Lean's standard three | theorem |\n\
         | argued | prose over a stated fragment, with a corpus of programs, none of which breaks it | argument |\n\
         | assumed | a row of the trusted base, page 9 | assumption |\n\
         | defined | a definition | definition |\n\
         | open | none of these | open |\n\
         | refuted | a countermodel is kept as a test | nothing: it is removed or repaired |\n\n\
         A label that ends in `.old`, or in a word such as `.early`, is a statement as it was first written; its countermodel stays as a test. \
         A label that ends in `.wrong` says which wrong implementations a specification rejects. A finding's number points to \
         [FINDINGS](FINDINGS.md), and an attack is [a program that tests a rule](attacks/README.md).\n\n",
    );
    out += &summary(s, &s.spec.join("STATUS.md"));
    for file in files(&s.spec.join("status"), "tsv") {
        let page = stem(&file);
        let _ = write!(out, "\n## {}\n\n{}", title(s, &page).0, rows(s, s.status.iter().filter(|r| r.page == page)));
    }
    out += &witnesses(s);
    out += &sentences(s, said);
    out += "\n## Controls\n\nEverything that was ever shown against a statement or a program, from `regress/`. Each stays.\n\n";
    out += &head(&["Page", "Lean", "attacks", "stops of the sketch", "recorded runs"]);
    for file in files(&s.spec.join("regress"), "tsv") {
        let page = stem(&file);
        let count = |k: &str| s.regress.iter().filter(|r| r.page == page && r.kind == k).count().to_string();
        out += &line([title(s, &page).0, count("lean"), count("attack"), count("sketch"), count("run")].into_iter());
    }
    out += "\n## Every theorem and the axioms it rests on\n\n";
    out += &head(&["Theorem", "Axioms", "In a row of the tables above"]);
    for d in s.lean.values().filter(|d| d.kind == "theorem") {
        let axioms = if d.axioms.is_empty() { "none".to_owned() } else { d.axioms.join(", ") };
        let of: Vec<&str> = s.status.iter().filter(|r| lean_names(&r.source).contains(&d.name.as_str())).map(|r| r.label.as_str()).collect();
        out += &line([format!("`{}`", d.name), axioms, if of.is_empty() { "-".into() } else { of.join(", ") }].into_iter());
    }
    out
}
