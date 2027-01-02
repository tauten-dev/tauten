//! From the source of a crate and its laws to what the verifier reads.
use crate::names::{hash, hex};
use proc_macro2::{Delimiter, Span, TokenStream, TokenTree};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::ops::{Range, RangeInclusive};
use syn::spanned::Spanned;
use syn::visit::Visit;
use syn::{Attribute, Block, Expr, Field, File, FnArg, ImplItemFn, Item, ItemConst, ItemFn, ItemImpl, ItemMod, ItemStruct, ReceiverKind, Signature, Type, Visibility};
use tauten_rules::{At, Duties, Law, Need};

/// The condition of compilation under which the verifier compiles, and nobody else. An annotation stands below it.
const VERIFIER: &str = "verus_keep_ghost";
/// The same for the reader of tauten.
const READER: &str = "tauten_reader";

/// Why the verifier is not given the source.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Obstacle {
    pub at: At,
    pub why: String,
}
impl fmt::Display for Obstacle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{}: {}", self.at, self.why) }
}

/// One law about one function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Claim {
    /// The function of the statement in the input of the verifier; it holds the id.
    pub statement: String,
    /// The function that it is about, as the result prints it: package and definition.
    pub subject: String,
    /// The law, by its definition and as the compiler prints it.
    pub law: String,
    pub printed: String,
    /// The copy of the law that has to fail.
    pub opposite: String,
    /// The lines of the law.
    pub file: String,
    pub lines: RangeInclusive<u32>,
    /// What the law leads to, as the compiler prints it, and where it stands.
    pub needs: Vec<(String, Option<At>)>,
}

/// What the verifier reads.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Prepared {
    pub files: BTreeMap<String, String>,
    pub claims: Vec<Claim>,
    /// The functions whose body the source tells the verifier not to look at.
    pub trusted: BTreeSet<At>,
    /// What a law leads to and nothing is said of: it has a loop, an early return or a `&mut` parameter, and no `verus_spec`.
    pub silent: BTreeSet<String>,
}

/// `root`: which of the files the compiler is given. `files`: every file that it read, by the path in the facts.
pub fn prepare(root: &str, files: &BTreeMap<String, String>, duties: &Duties) -> Result<Prepared, Vec<Obstacle>> {
    let mut obstacles = vec![];
    let mut read: BTreeMap<&str, Source<'_>> = BTreeMap::new();
    for (path, text) in files {
        match Source::read(path, text) {
            Ok(s) => {
                obstacles.extend(s.obstacles.iter().cloned());
                read.insert(path, s);
            }
            Err(o) => obstacles.push(o),
        }
    }
    let mut p = Prepared { files: BTreeMap::new(), claims: vec![], trusted: BTreeSet::new(), silent: BTreeSet::new() };
    let renamed: BTreeSet<String> = read.values().flat_map(|s| s.renamed.iter().cloned()).collect();
    let behind = read.values().any(|s| s.behind);
    if !behind {
        read.values_mut().for_each(Source::open_fields);
    }
    let mut specified: BTreeSet<&str> = BTreeSet::new();
    for law in &duties.laws {
        match read.get_mut(law.at.file.as_str()).ok_or_else(|| "the compiler did not name its file".to_owned()).and_then(|s| s.law(law)) {
            Ok((lines, opposite)) => p.claims.extend(law.about.iter().map(|about| claim(duties, law, &about.name, &lines, &opposite))),
            Err(why) => obstacles.push(Obstacle { at: law.at.clone(), why }),
        }
        for need in &law.needs {
            if !specified.insert(&need.printed) {
                continue;
            }
            let name = need.printed.rsplit("::").next().unwrap_or_default();
            let open = need.alone && !renamed.contains(name);
            if need.constant {
                constant(&mut read, name, open);
            }
            // What is none of this crate the report does not name, and then the claim is not concluded.
            let Need { at: Some(at), .. } = need else { continue };
            match read.get_mut(at.file.as_str()).ok_or_else(|| "the compiler did not name its file".to_owned()).and_then(|s| s.specify(at.line, open)) {
                Ok(true) => {}
                Ok(false) => drop(p.silent.insert(need.printed.clone())),
                Err(why) => obstacles.push(Obstacle { at: at.clone(), why }),
            }
        }
    }
    if !files.contains_key(root) {
        obstacles.push(Obstacle { at: At { file: root.to_owned(), line: 1 }, why: "the compiler did not read the root of the crate".into() });
    }
    if !obstacles.is_empty() {
        obstacles.sort();
        obstacles.dedup();
        return Err(obstacles);
    }
    for (path, s) in read {
        p.trusted.extend(s.functions.iter().filter(|f| f.trusted).map(|f| At { file: path.to_owned(), line: f.lines.0 }));
        let mut text = s.edited();
        if path == root {
            text += &statements(duties);
        }
        p.files.insert(path.to_owned(), text);
    }
    Ok(p)
}

/// Shows the value of a constant in every module. Of two with one name, neither: then the verifier does not know the value.
fn constant(read: &mut BTreeMap<&str, Source<'_>>, name: &str, open: bool) {
    let all: Vec<(&str, Constant)> = read.iter().flat_map(|(path, s)| s.constants.iter().filter(|c| c.name == name).map(|c| (*path, c.clone()))).collect();
    if let [(path, c)] = all.as_slice()
        && let Some(Source { edits, .. }) = read.get_mut(path)
    {
        edits.push((c.whole.start..c.whole.start, "verus! { ".into()));
        if open {
            edits.extend(c.opened.clone());
        }
        edits.push((c.whole.end..c.whole.end, " }".into()));
    }
}

fn id(duties: &Duties, subject: &str, law: &str) -> String {
    format!("claim_{}", &hex(&hash(format!("{}\n{subject}\n{law}", duties.package).as_bytes()))[..32])
}

fn claim(duties: &Duties, law: &Law, subject: &str, lines: &RangeInclusive<u32>, opposite: &str) -> Claim {
    Claim {
        statement: format!("{STATEMENTS}::{}", id(duties, subject, &law.name)),
        subject: format!("{}::{subject}", duties.package),
        law: format!("{}::{}", duties.package, law.name),
        printed: law.printed.clone(),
        opposite: opposite.to_owned(),
        file: law.at.file.clone(),
        lines: lines.clone(),
        needs: law.needs.iter().map(|n| (n.printed.clone(), n.at.clone())).collect(),
    }
}

const STATEMENTS: &str = "tauten_claims";

/// The claims, in the words of the verifier. They follow the source, so no line of it moves.
fn statements(duties: &Duties) -> String {
    let mut text = format!("\nmod {STATEMENTS} {{ use vstd::prelude::*; verus! {{\n");
    for law in &duties.laws {
        for about in &law.about {
            let (l, f) = (&law.printed, &about.printed);
            text += &format!(
                "proof fn {}() ensures forall|a| call_requires(crate::{l}, a), forall|a, held: bool| call_ensures(crate::{l}, a, held) ==> held, forall|a| call_requires(crate::{f}, a) {{}}\n",
                id(duties, &about.name, &law.name)
            );
        }
    }
    text + "} }\n"
}

struct Source<'a> {
    text: &'a str,
    functions: Vec<Written>,
    obstacles: Vec<Obstacle>,
    edits: Vec<Edit>,
    /// What already stands in the macro of the verifier, by its first byte.
    wrapped: BTreeSet<usize>,
    constants: Vec<Constant>,
    /// What makes each field public that is not.
    fields: Vec<Edit>,
    /// The names that an `as` gives.
    renamed: BTreeSet<String>,
    /// Does a type here stand for another one, by `Deref`? Then whether a field can be seen decides which field is meant.
    behind: bool,
}

type Edit = (Range<usize>, String);

#[derive(Clone)]
struct Constant {
    name: String,
    whole: Range<usize>,
    /// What makes it public, if it is not.
    opened: Option<Edit>,
}

/// What makes something public whose visibility is this one, and that begins here without it.
fn opened(vis: &Visibility, start: usize) -> Option<Edit> {
    match vis {
        Visibility::Public(_) => None,
        Visibility::Inherited => Some((start..start, "pub ".into())),
        Visibility::Restricted(r) => Some((r.span().byte_range(), "pub".into())),
    }
}

/// One function as it is written.
#[derive(Clone)]
struct Written {
    name: String,
    /// The first line of its signature, the line of its name, and its last line.
    lines: (u32, u32, u32),
    whole: Range<usize>,
    /// From the parameters to the end of the body.
    rest: Range<usize>,
    /// The item that goes into the macro of the verifier with it: itself, or the implementation that it stands in.
    item: Range<usize>,
    place: Stands,
    /// What makes it public, if it is not.
    opened: Option<Edit>,
    mark: Option<Range<usize>>,
    /// Has it a specification of its own?
    specified: bool,
    trusted: bool,
    /// The type that it is written to return.
    answers: Option<Range<usize>>,
    /// The block, with its braces.
    body: Range<usize>,
    /// A loop, an end before its end, or a parameter that it changes: then its body is no specification.
    winding: bool,
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum Stands {
    InAModule,
    InItsImplementation,
    /// As the implementation of a trait.
    ForATrait,
}

fn line(n: usize) -> u32 { u32::try_from(n).unwrap_or(u32::MAX) }

impl<'a> Source<'a> {
    fn read(path: &str, text: &'a str) -> Result<Self, Obstacle> {
        let at = |line| At { file: path.to_owned(), line };
        if !path.ends_with(".rs") || text.starts_with('\u{feff}') {
            return Err(Obstacle { at: at(1), why: "only files of Rust without a mark of the byte order are handed to the verifier".into() });
        }
        let refused = |span: Span, why: String| Obstacle { at: at(line(span.start().line)), why };
        let tokens: TokenStream = text.parse().map_err(|e: proc_macro2::LexError| refused(e.span(), e.to_string()))?;
        let file: File = syn::parse2(tokens.clone()).map_err(|e| refused(e.span(), e.to_string()))?;
        let mut s = Source { text, functions: vec![], obstacles: vec![], edits: vec![], wrapped: BTreeSet::new(), constants: vec![], fields: vec![], renamed: BTreeSet::new(), behind: false };
        let mut seen = Seen { functions: vec![], allowed: vec![], starts: vec![], around: None, constants: vec![], fields: vec![], behind: false };
        seen.starts.extend(file.items.first().map(|i| i.span().byte_range().start));
        seen.visit_file(&file);
        // The names of the verifier, in each module; on a line that is there.
        s.edits.extend(seen.starts.iter().map(|n| (*n..*n, "use vstd::prelude::*; ".to_owned())));
        (s.functions, s.constants, s.fields, s.behind) = (seen.functions, seen.constants, seen.fields, seen.behind);
        renamed(tokens.clone(), &mut s.renamed);
        let mut found = vec![];
        conditions(tokens, &seen.allowed, &mut found);
        s.obstacles = found.into_iter().map(|(span, why)| refused(span, why)).collect();
        Ok(s)
    }

    /// The one function whose signature begins on this line.
    fn on(&self, line: u32) -> Result<Written, String> {
        let mut all = self.functions.iter().filter(|f| (f.lines.0..=f.lines.1).contains(&line));
        match (all.next(), all.next()) {
            (Some(f), None) => Ok(f.clone()),
            (None, _) => Err("no function is written here; one that a macro writes is not handed to the verifier".into()),
            _ => Err("two functions begin on this line".into()),
        }
    }

    /// Claims the law and its opposite. Gives its lines, and the opposite as the compiler prints it.
    fn law(&mut self, law: &Law) -> Result<(RangeInclusive<u32>, String), String> {
        let f = self.on(law.at.line)?;
        let Some(mark) = f.mark.clone() else { return Err(format!("the mark of a law is written `#[cfg_attr({READER}, tauten::law)]`")) };
        if f.place != Stands::InAModule {
            return Err("a law is a function of a module, and no method".into());
        }
        if f.specified || f.trusted {
            return Err("a law has no annotation: what is claimed of it, tauten writes".into());
        }
        self.edits.push((mark, "#[verus_spec(tauten_held => ensures tauten_held)]".into()));
        let name = format!("tauten_not_{}", f.name);
        // Without the comments and the ends of lines.
        let rest: TokenStream = self.text[f.rest].parse().map_err(|e: proc_macro2::LexError| e.to_string())?;
        let opposite = format!(" #[verus_spec(tauten_held => ensures !tauten_held)] fn {name}{rest}");
        self.edits.push((f.whole.end..f.whole.end, opposite));
        let printed = match law.printed.rsplit_once("::") {
            Some((module, _)) => format!("{module}::{name}"),
            None => name,
        };
        Ok((f.lines.0..=f.lines.2, printed))
    }

    /// A specification of the verifier is read in every module, and so is what it names. In the program nothing changes by it.
    fn open_fields(&mut self) { self.edits.append(&mut self.fields); }

    /// Makes the body of the function its specification, if it has no other and can be one. False: nothing is said of its answer.
    fn specify(&mut self, line: u32, open: bool) -> Result<bool, String> {
        let f = self.on(line)?;
        // After what goes before it at the same place.
        let opened = f.opened.clone().filter(|_| open && f.place != Stands::ForATrait);
        if f.specified || f.trusted || f.mark.is_some() {
            self.edits.extend(opened);
            return Ok(true);
        }
        let Some(answers) = f.answers.map(|t| &self.text[t]) else { return Ok(true) };
        if f.winding || f.place == Stands::ForATrait {
            self.edits.extend(opened);
            return Ok(false);
        }
        if self.wrapped.insert(f.item.start) {
            self.edits.push((f.item.start..f.item.start, "verus! { ".into()));
            self.edits.push((f.item.end..f.item.end, " }".into()));
        }
        self.edits.push((f.whole.start..f.whole.start, "#[vstd::contrib::auto_spec] ".into()));
        self.edits.extend(opened);
        // In a specification a number that is written without a type has none, and the type of the answer does not reach it.
        self.edits.push((f.body.start + 1..f.body.start + 1, format!(" let tauten_answer: {answers} = {{")));
        self.edits.push((f.body.end - 1..f.body.end - 1, "}; tauten_answer ".into()));
        Ok(true)
    }

    fn edited(&self) -> String {
        let mut edits: Vec<_> = self.edits.iter().collect();
        // Of two at one place, the one that was asked for first stands first.
        edits.sort_by_key(|(r, _)| (r.start, r.end));
        let (mut out, mut from) = (String::new(), 0);
        for (r, new) in edits {
            out += &self.text[from..r.start];
            out += new;
            from = r.end;
        }
        out + &self.text[from..]
    }
}

/// What the walk over a file finds.
struct Seen {
    functions: Vec<Written>,
    /// The annotations, which are the only conditions of compilation that there may be.
    allowed: Vec<Range<usize>>,
    /// The first item of each module.
    starts: Vec<usize>,
    around: Option<(Range<usize>, Stands)>,
    constants: Vec<Constant>,
    fields: Vec<Edit>,
    behind: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Annotation {
    Mark,
    Specification,
    Trust,
    Test,
}

/// What the attribute is, if it is one of the four that may stand here.
fn annotation(a: &Attribute) -> Option<Annotation> {
    let syn::Meta::List(list) = &a.meta else { return None };
    let words: Vec<String> = list.tokens.clone().into_iter().take(6).map(|t| match t {
        TokenTree::Group(_) => "(..)".to_owned(),
        t => t.to_string(),
    }).collect();
    let words: Vec<&str> = words.iter().map(String::as_str).collect();
    let length = list.tokens.clone().into_iter().count();
    if list.path.is_ident("cfg") {
        return (words == ["test"]).then_some(Annotation::Test);
    }
    if !list.path.is_ident("cfg_attr") || length != words.len() {
        return None;
    }
    match words.as_slice() {
        [READER, ",", "tauten", ":", ":", "law"] => Some(Annotation::Mark),
        [VERIFIER, ",", "verus_spec", "(..)"] => Some(Annotation::Specification),
        [VERIFIER, ",", "verifier", ":", ":", "external_body"] => Some(Annotation::Trust),
        _ => None,
    }
}

impl Seen {
    fn function(&mut self, attrs: &[Attribute], vis: &Visibility, sig: &Signature, block: &Block, whole: Span) {
        let has = |which| attrs.iter().find(|a| annotation(a) == Some(which)).map(|a| a.span().byte_range());
        let first = if matches!(vis, Visibility::Inherited) { sig.span() } else { vis.span() };
        let whole_range = whole.byte_range();
        let (item, place) = self.around.clone().unwrap_or((whole_range.clone(), Stands::InAModule));
        let unique = |t: &Type| matches!(t, Type::Reference(r) if r.mutability.is_some());
        let changes = sig.inputs.iter().any(|i| match i {
            FnArg::Receiver(r) => match &r.kind {
                ReceiverKind::Reference(_, _, m) => m.is_some(),
                ReceiverKind::Typed(_, t) => unique(t),
                _ => false,
            },
            FnArg::Typed(t) => unique(&t.ty),
        });
        let mut body = Body { winding: changes };
        body.visit_block(block);
        self.functions.push(Written {
            name: sig.ident.to_string(),
            lines: (line(first.start().line), line(sig.ident.span().start().line), line(block.brace_token.span.close().end().line)),
            rest: sig.ident.span().byte_range().end..whole_range.end,
            whole: whole_range,
            item,
            place,
            opened: opened(vis, sig.span().byte_range().start),
            mark: has(Annotation::Mark),
            specified: has(Annotation::Specification).is_some(),
            trusted: has(Annotation::Trust).is_some(),
            answers: match &sig.output {
                syn::ReturnType::Type(_, t) => Some(t.span().byte_range()),
                syn::ReturnType::Default => None,
            },
            body: block.brace_token.span.open().byte_range().start..block.brace_token.span.close().byte_range().end,
            winding: body.winding,
        });
    }
}

impl<'ast> Visit<'ast> for Seen {
    fn visit_attribute(&mut self, a: &'ast Attribute) { self.allowed.extend(annotation(a).map(|_| a.span().byte_range())); }
    fn visit_item_fn(&mut self, f: &'ast ItemFn) {
        self.function(&f.attrs, &f.vis, &f.sig, &f.block, f.span());
        syn::visit::visit_item_fn(self, f);
    }
    fn visit_impl_item_fn(&mut self, f: &'ast ImplItemFn) {
        self.function(&f.attrs, &f.vis, &f.sig, &f.block, f.span());
        syn::visit::visit_impl_item_fn(self, f);
    }
    fn visit_item_const(&mut self, c: &'ast ItemConst) {
        let opened = opened(&c.vis, c.const_token.span().byte_range().start);
        self.constants.push(Constant { name: c.ident.to_string(), whole: c.span().byte_range(), opened });
        syn::visit::visit_item_const(self, c);
    }
    fn visit_item_struct(&mut self, s: &'ast ItemStruct) {
        for Field { vis, ident, ty, .. } in &s.fields {
            let start = ident.as_ref().map_or_else(|| ty.span(), Spanned::span).byte_range().start;
            self.fields.extend(opened(vis, start));
        }
        syn::visit::visit_item_struct(self, s);
    }
    fn visit_item_impl(&mut self, i: &'ast ItemImpl) {
        self.behind |= i.trait_.as_ref().and_then(|(t, _)| t.segments.last()).is_some_and(|s| s.ident == "Deref");
        let place = if i.trait_.is_some() { Stands::ForATrait } else { Stands::InItsImplementation };
        let before = self.around.replace((i.span().byte_range(), place));
        syn::visit::visit_item_impl(self, i);
        self.around = before;
    }
    fn visit_item_mod(&mut self, m: &'ast ItemMod) {
        let first: Option<&Item> = m.content.as_ref().and_then(|(_, items)| items.first());
        self.starts.extend(first.map(|i| i.span().byte_range().start));
        syn::visit::visit_item_mod(self, m);
    }
}

/// What a body has that keeps it from being a specification. A function inside it is one of its own.
struct Body {
    winding: bool,
}
impl<'ast> Visit<'ast> for Body {
    fn visit_expr(&mut self, e: &'ast Expr) {
        self.winding |= matches!(e, Expr::Loop(_) | Expr::While(_) | Expr::ForLoop(_) | Expr::Return(_) | Expr::Try(_));
        syn::visit::visit_expr(self, e);
    }
    fn visit_item(&mut self, _: &'ast Item) {}
}

/// Every place where the compiler is asked under which conditions it compiles, and that is no annotation. In the text of a macro too.
fn conditions(tokens: TokenStream, allowed: &[Range<usize>], found: &mut Vec<(Span, String)>) {
    let all: Vec<TokenTree> = tokens.into_iter().collect();
    for (n, t) in all.iter().enumerate() {
        if allowed.iter().any(|a| a.contains(&t.span().byte_range().start)) {
            continue;
        }
        let (before, after) = (n.checked_sub(1).map(|n| all[n].to_string()), all.get(n + 1).map(ToString::to_string));
        match t {
            TokenTree::Group(g) => {
                let attribute = g.delimiter() == Delimiter::Bracket && matches!(before.as_deref(), Some("#" | "!"));
                let first = g.stream().into_iter().next().map(|t| t.to_string());
                if attribute && first.as_deref().map(plain) == Some("cfg") && !allowed.iter().any(|a| a.contains(&g.span().byte_range().start)) {
                    found.push((g.span(), "a condition of compilation: the verifier might see another program than the one that is built".into()));
                }
                conditions(g.stream(), allowed, found);
            }
            TokenTree::Ident(i) => {
                let word = i.to_string();
                let word = plain(&word);
                let asked = word == "cfg" && (after.as_deref() == Some("!") || after.as_deref() == Some("as") || before.as_deref() == Some(":"));
                let own = ["cfg_attr", "cfg_select", "cfg_eval", VERIFIER, READER, "tauten", "vstd", "verus", "verus_spec", "verifier"];
                if asked || own.contains(&word) {
                    let text = format!("`{word}` stands outside the annotations that there are: the mark of a law, `verus_spec(..)` and `verifier::external_body`, each alone in its `cfg_attr`");
                    found.push((i.span(), text));
                }
            }
            TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
    }
}

fn renamed(tokens: TokenStream, found: &mut BTreeSet<String>) {
    let mut after_as = false;
    for t in tokens {
        match &t {
            TokenTree::Group(g) => renamed(g.stream(), found),
            TokenTree::Ident(i) if after_as => drop(found.insert(plain(&i.to_string()).to_owned())),
            _ => {}
        }
        after_as = matches!(&t, TokenTree::Ident(i) if *i == "as");
    }
}

fn plain(word: &str) -> &str { word.strip_prefix("r#").unwrap_or(word) }
