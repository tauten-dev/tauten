//! What is written in one file: its functions, its types, and the annotations, each with its bytes.
use proc_macro2::{Span, TokenStream, TokenTree};
use std::ops::{Range, RangeInclusive};
use syn::spanned::Spanned;
use syn::visit::Visit;
use syn::{Attribute, Block, Expr, File, FnArg, ImplItemConst, ImplItemFn, Item, ItemConst, ItemEnum, ItemFn, ItemImpl, ItemMod, ItemStatic, ItemStruct, ItemTrait, ItemUnion, Pat, ReceiverKind, Signature, TraitItemFn, Type, Visibility};

/// The condition of compilation under which the verifier compiles, and nobody else. An annotation stands below it.
pub const VERIFIER: &str = "verus_keep_ghost";
/// The same for the reader of tauten.
pub const READER: &str = "tauten_reader";

pub type Bytes = Range<usize>;
/// What makes something public, if it is not.
pub type Opened = Option<(Bytes, String)>;

/// One file. No byte of an annotation is missing in `annotations`, and no other byte is in it.
#[derive(Default)]
pub struct Written {
    pub functions: Vec<Function>,
    pub implementations: Vec<Implementation>,
    pub constants: Vec<Constant>,
    pub types: Vec<Typed>,
    /// What makes each field public that is not.
    pub fields: Vec<(Bytes, String)>,
    /// The same for the modules.
    pub modules: Vec<(Bytes, String)>,
    pub annotations: Vec<Bytes>,
    /// What gives the names of the verifier to each expression of a specification, and to nothing else: text, and where it goes.
    pub named: Vec<(usize, String)>,
}

#[derive(Clone)]
pub struct Function {
    /// Where its name stands, which is what it is known by.
    pub name: Bytes,
    pub lines: RangeInclusive<u32>,
    pub whole: Bytes,
    /// Where its signature begins, below its attributes.
    pub head: usize,
    pub place: Place,
    pub opened: Opened,
    pub mark: bool,
    /// Its specification, if it has one.
    pub specified: Option<Bytes>,
    pub trusted: bool,
    pub generics: String,
    pub bounds: String,
    pub takes: Vec<Parameter>,
    /// The type that it is written to return.
    pub answers: Option<String>,
    /// From the parameters to the end of the body.
    pub rest: Bytes,
    /// The block, with its braces.
    pub body: Bytes,
    /// Has it a `for`? The verifier writes an attribute of its own on each, without the path.
    pub counts: bool,
    /// Has it a closure?
    pub closes: bool,
    /// Why its body is no specification, if the text shows that it is none.
    pub winding: Option<&'static str>,
}

#[derive(Clone)]
pub struct Parameter {
    /// None if it has a pattern.
    pub name: Option<String>,
    /// For `self` the word of its type, with `Self`.
    pub of: String,
    pub receiver: bool,
    /// What is behind it, if it is written as a `&mut`. Whether it is one, the compiler says.
    pub behind: Option<String>,
    /// Of an array, a slice or a text, or what is behind a reference to one, what it holds. Only the compiler says that.
    pub many: Option<String>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Place {
    Module,
    /// In this one of [`Written::implementations`].
    Implementation(usize),
    /// With a body that an implementation may leave as it is.
    Trait,
}

#[derive(Clone)]
pub struct Implementation {
    pub whole: Bytes,
    pub head: usize,
    pub generics: String,
    pub bounds: String,
    pub of: String,
    /// The trait, and what it is written with. Which one it is, the compiler says.
    pub by: Option<(String, Option<String>)>,
}

pub struct Constant {
    pub name: Bytes,
    pub whole: Bytes,
    pub head: usize,
    pub opened: Opened,
    /// In this one of [`Written::implementations`].
    pub within: Option<usize>,
}

/// A type or a trait.
pub struct Typed {
    pub name: Bytes,
    pub whole: Bytes,
    pub head: usize,
    pub trusted: bool,
}

pub fn read(text: &str) -> Result<Written, (u32, String)> {
    let refused = |span: Span, why: String| (line(span.start().line), why);
    let file: File = syn::parse_file(text).map_err(|e| refused(e.span(), e.to_string()))?;
    let mut w = Walk { text, found: Written::default(), around: Place::Module };
    w.visit_file(&file);
    Ok(w.found)
}

fn line(n: usize) -> u32 { u32::try_from(n).unwrap_or(u32::MAX) }

struct Walk<'a> {
    text: &'a str,
    found: Written,
    around: Place,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Annotation {
    Mark,
    Specification,
    Trust,
}

/// What the attribute is, if it is one that may stand here.
fn annotation(a: &Attribute) -> Option<Annotation> {
    let syn::Meta::List(list) = &a.meta else { return None };
    let words: Vec<String> = list.tokens.clone().into_iter().map(|t| match t {
        TokenTree::Group(_) => "(..)".to_owned(),
        t => t.to_string(),
    }).collect();
    let words: Vec<&str> = words.iter().map(String::as_str).collect();
    match words.as_slice() {
        _ if !list.path.is_ident("cfg_attr") => None,
        [READER, ",", "tauten", ":", ":", "law"] => Some(Annotation::Mark),
        [VERIFIER, ",", "verus_spec", "(..)"] => Some(Annotation::Specification),
        [VERIFIER, ",", "verifier", ":", ":", "external_body"] => Some(Annotation::Trust),
        _ => None,
    }
}

/// What makes something public whose visibility is this one, and that begins here without it.
fn opened(vis: &Visibility, start: usize) -> Opened {
    match vis {
        Visibility::Public(_) => None,
        Visibility::Inherited => Some((start..start, "pub ".into())),
        Visibility::Restricted(r) => Some((r.span().byte_range(), "pub".into())),
    }
}

impl Walk<'_> {
    fn text(&self, part: &impl Spanned) -> String { self.text[part.span().byte_range()].to_owned() }
    /// The bytes of the annotations of these kinds among the attributes; they are annotations from now on.
    fn annotated(&mut self, attrs: &[Attribute], which: Annotation) -> Option<Bytes> {
        let found: Vec<Bytes> = attrs.iter().filter(|a| annotation(a) == Some(which)).map(|a| a.span().byte_range()).collect();
        self.found.annotations.extend(found.iter().cloned());
        if which == Annotation::Specification {
            self.found.named.extend(attrs.iter().filter(|a| annotation(a) == Some(which)).flat_map(named));
        }
        found.into_iter().next()
    }

    fn function(&mut self, attrs: &[Attribute], vis: &Visibility, sig: &Signature, block: &Block, whole: Span) {
        let first = if matches!(vis, Visibility::Inherited) { sig.span() } else { vis.span() };
        let whole = whole.byte_range();
        let mut body = Winding(None);
        body.visit_block(block);
        let takes: Vec<Parameter> = sig.inputs.iter().map(|i| self.parameter(i)).collect();
        if takes.iter().any(|p| p.name.is_none()) {
            body.0 = Some("a pattern as a parameter");
        }
        let f = Function {
            name: sig.ident.span().byte_range(),
            lines: line(first.start().line)..=line(block.brace_token.span.close().end().line),
            head: first.byte_range().start,
            place: self.around,
            opened: opened(vis, sig.span().byte_range().start),
            mark: self.annotated(attrs, Annotation::Mark).is_some(),
            specified: self.annotated(attrs, Annotation::Specification),
            trusted: self.annotated(attrs, Annotation::Trust).is_some(),
            generics: if sig.generics.lt_token.is_some() { self.text(&sig.generics) } else { String::new() },
            bounds: sig.generics.where_clause.as_ref().map_or_else(String::new, |w| self.text(w)),
            takes,
            answers: match &sig.output {
                syn::ReturnType::Type(_, t) => Some(self.text(&**t)),
                syn::ReturnType::Default => None,
            },
            rest: sig.ident.span().byte_range().end..whole.end,
            body: block.brace_token.span.open().byte_range().start..block.brace_token.span.close().byte_range().end,
            counts: inside(block).0,
            closes: inside(block).1,
            winding: body.0,
            whole,
        };
        self.found.functions.push(f);
    }

    fn parameter(&self, i: &FnArg) -> Parameter {
        let behind = |t: &Type| match t {
            Type::Reference(r) if r.mutability.is_some() => Some(self.text(&*r.elem)),
            _ => None,
        };
        match i {
            FnArg::Receiver(r) => {
                let (of, behind) = match &r.kind {
                    ReceiverKind::Value => ("Self".to_owned(), None),
                    ReceiverKind::Reference(and, lifetime, m) => {
                        let lifetime = lifetime.as_ref().map_or_else(String::new, |l| format!("{} ", self.text(l)));
                        let _ = and;
                        (format!("&{lifetime}Self"), m.is_some().then(|| "Self".into()))
                    }
                    ReceiverKind::Typed(_, t) => (self.text(&**t), behind(t)),
                    _ => ("Self".to_owned(), None),
                };
                Parameter { name: Some("self".into()), of, receiver: true, behind, many: None }
            }
            FnArg::Typed(t) => {
                let name = match &*t.pat {
                    Pat::Ident(p) if p.by_ref.is_none() && p.subpat.is_none() => Some(p.ident.to_string()),
                    _ => None,
                };
                Parameter { name, of: self.text(&*t.ty), receiver: false, behind: behind(&t.ty), many: None }
            }
        }
    }

    fn typed(&mut self, name: &syn::Ident, attrs: &[Attribute], vis: &Visibility, keyword: Span, whole: Span) {
        let trusted = self.annotated(attrs, Annotation::Trust).is_some();
        let head = if matches!(vis, Visibility::Inherited) { keyword } else { vis.span() }.byte_range().start;
        self.found.types.push(Typed { name: name.span().byte_range(), whole: whole.byte_range(), head, trusted });
    }
    fn constant(&mut self, name: &syn::Ident, vis: &Visibility, keyword: Span, whole: Span) {
        let start = keyword.byte_range().start;
        let head = if matches!(vis, Visibility::Inherited) { start } else { vis.span().byte_range().start };
        let within = match self.around {
            Place::Implementation(n) => Some(n),
            _ => None,
        };
        // A constant of the implementation of a trait is as public as the trait.
        let of_a_trait = within.is_some_and(|n| self.found.implementations[n].by.is_some());
        let opened = opened(vis, start).filter(|_| !of_a_trait);
        self.found.constants.push(Constant { name: name.span().byte_range(), whole: whole.byte_range(), head, opened, within });
    }
    fn inside(&mut self, place: Place, walk: impl FnOnce(&mut Self)) {
        let before = std::mem::replace(&mut self.around, place);
        walk(self);
        self.around = before;
    }
}

impl<'ast> Visit<'ast> for Walk<'_> {
    fn visit_item_fn(&mut self, f: &'ast ItemFn) {
        self.function(&f.attrs, &f.vis, &f.sig, &f.block, f.span());
        // What is written in its body stands in no implementation.
        self.inside(Place::Module, |w| syn::visit::visit_item_fn(w, f));
    }
    fn visit_impl_item_fn(&mut self, f: &'ast ImplItemFn) {
        self.function(&f.attrs, &f.vis, &f.sig, &f.block, f.span());
        self.inside(Place::Module, |w| syn::visit::visit_impl_item_fn(w, f));
    }
    fn visit_trait_item_fn(&mut self, f: &'ast TraitItemFn) {
        if let Some(block) = &f.default {
            self.function(&f.attrs, &Visibility::Inherited, &f.sig, block, f.span());
        }
        self.inside(Place::Module, |w| syn::visit::visit_trait_item_fn(w, f));
    }
    fn visit_expr(&mut self, e: &'ast Expr) {
        // The invariants of a loop.
        let attrs = match e {
            Expr::While(w) => &w.attrs,
            Expr::Loop(l) => &l.attrs,
            Expr::ForLoop(f) => &f.attrs,
            _ => return syn::visit::visit_expr(self, e),
        };
        let before = self.found.named.len();
        self.annotated(attrs, Annotation::Specification);
        if matches!(e, Expr::ForLoop(_)) && self.found.named.len() > before {
            // See [`Function::counts`]: the verifier looks for the name without the path.
            self.found.named.remove(before);
        }
        syn::visit::visit_expr(self, e);
    }
    fn visit_item_const(&mut self, c: &'ast ItemConst) {
        self.constant(&c.ident, &c.vis, c.const_token.span(), c.span());
        syn::visit::visit_item_const(self, c);
    }
    fn visit_item_static(&mut self, c: &'ast ItemStatic) {
        self.constant(&c.ident, &c.vis, c.static_token.span(), c.span());
        syn::visit::visit_item_static(self, c);
    }
    fn visit_impl_item_const(&mut self, c: &'ast ImplItemConst) {
        self.constant(&c.ident, &c.vis, c.const_token.span(), c.span());
        syn::visit::visit_impl_item_const(self, c);
    }
    fn visit_item_struct(&mut self, s: &'ast ItemStruct) {
        self.typed(&s.ident, &s.attrs, &s.vis, s.struct_token.span(), s.span());
        for f in &s.fields {
            let start = f.ident.as_ref().map_or_else(|| f.ty.span(), Spanned::span).byte_range().start;
            self.found.fields.extend(opened(&f.vis, start));
        }
        syn::visit::visit_item_struct(self, s);
    }
    fn visit_item_enum(&mut self, e: &'ast ItemEnum) {
        self.typed(&e.ident, &e.attrs, &e.vis, e.enum_token.span(), e.span());
        syn::visit::visit_item_enum(self, e);
    }
    fn visit_item_union(&mut self, u: &'ast ItemUnion) {
        self.typed(&u.ident, &u.attrs, &u.vis, u.union_token.span(), u.span());
        syn::visit::visit_item_union(self, u);
    }
    fn visit_item_trait(&mut self, t: &'ast ItemTrait) {
        // Trust in a trait is no annotation: nobody could say in what.
        let first = t.unsafety.as_ref().map_or_else(|| t.trait_token.span(), Spanned::span);
        self.typed(&t.ident, &[], &t.vis, first, t.span());
        self.inside(Place::Trait, |w| syn::visit::visit_item_trait(w, t));
    }
    fn visit_item_impl(&mut self, i: &'ast ItemImpl) {
        let by = i.trait_.as_ref().map(|(t, _)| {
            let last = t.segments.last();
            let with = last.and_then(|s| match &s.arguments {
                syn::PathArguments::AngleBracketed(a) => a.args.first().map(|a| self.text(a)),
                _ => None,
            });
            (self.text(t), with)
        });
        let first = i.unsafety.as_ref().map_or_else(|| i.impl_token.span(), Spanned::span);
        self.found.implementations.push(Implementation {
            whole: i.span().byte_range(),
            head: first.byte_range().start,
            generics: if i.generics.lt_token.is_some() { self.text(&i.generics) } else { String::new() },
            bounds: i.generics.where_clause.as_ref().map_or_else(String::new, |w| self.text(w)),
            of: self.text(&*i.self_ty),
            by,
        });
        let n = self.found.implementations.len() - 1;
        self.inside(Place::Implementation(n), |w| syn::visit::visit_item_impl(w, i));
    }
    fn visit_item_mod(&mut self, m: &'ast ItemMod) {
        self.found.modules.extend(opened(&m.vis, m.mod_token.span().byte_range().start));
        self.inside(Place::Module, |w| syn::visit::visit_item_mod(w, m));
    }
}

/// Is there a `for` in it, and a closure?
fn inside(block: &Block) -> (bool, bool) {
    struct Inside(bool, bool);
    impl<'ast> Visit<'ast> for Inside {
        fn visit_expr(&mut self, e: &'ast Expr) {
            self.0 |= matches!(e, Expr::ForLoop(_));
            self.1 |= matches!(e, Expr::Closure(_));
            syn::visit::visit_expr(self, e);
        }
        fn visit_item(&mut self, _: &'ast Item) {}
    }
    let mut i = Inside(false, false);
    i.visit_block(block);
    (i.0, i.1)
}

/// What a body has that keeps it from being a specification. A function inside it is one of its own.
struct Winding(Option<&'static str>);
impl<'ast> Visit<'ast> for Winding {
    fn visit_expr(&mut self, e: &'ast Expr) {
        match e {
            Expr::Loop(_) | Expr::While(_) | Expr::ForLoop(_) => self.0 = Some("a loop"),
            Expr::Return(_) | Expr::Try(_) => self.0 = Some("an early return"),
            _ => {}
        }
        syn::visit::visit_expr(self, e);
    }
    fn visit_pat_ident(&mut self, p: &'ast syn::PatIdent) {
        if p.mutability.is_some() {
            self.0 = Some("a variable that changes");
        }
        syn::visit::visit_pat_ident(self, p);
    }
    fn visit_item(&mut self, _: &'ast Item) {}
}

/// The words of the verifier that begin a part of a specification, each followed by expressions with commas between them.
const PARTS: [&str; 9] = ["requires", "ensures", "recommends", "decreases", "returns", "default_ensures", "invariant", "invariant_except_break", "invariant_ensures"];
/// Those that are followed by something else.
const OTHER: [&str; 5] = ["opens_invariants", "no_unwind", "via", "when", "with"];
const NAMED: [&str; 2] = ["({ #[allow(unused_imports)] use ::vstd::prelude::*; (", ") })"];

/// What goes into the annotation with a specification. The author writes `verus_spec(x => ensures s@.len() > 0)`, and the names and the
/// methods of the verifier's library have to be known in there. They are brought into each expression by itself, so that no line of the
/// program can mean one of them.
fn named(a: &Attribute) -> Vec<(usize, String)> {
    let syn::Meta::List(list) = &a.meta else { return vec![] };
    let mut all = list.tokens.clone().into_iter().skip(2);
    let (Some(name), Some(TokenTree::Group(g))) = (all.next(), all.next()) else { return vec![] };
    let mut found = vec![(name.span().byte_range().start, "::vstd::prelude::".to_owned())];
    for e in expressions(g.stream()) {
        found.extend([(e.start, NAMED[0].to_owned()), (e.end, NAMED[1].to_owned())]);
    }
    found
}

/// The bytes of each expression in a specification.
fn expressions(text: TokenStream) -> Vec<Bytes> {
    let all: Vec<TokenTree> = text.into_iter().collect();
    let (mut found, mut n, mut inside) = (vec![], 0, false);
    let word = |t: &TokenTree, of: &[&str]| matches!(t, TokenTree::Ident(i) if of.contains(&i.to_string().as_str()));
    while n < all.len() {
        if word(&all[n], &PARTS) || word(&all[n], &OTHER) {
            inside = word(&all[n], &PARTS);
            n += 1;
        } else if !inside || is(&all[n], ',') {
            n += 1;
        } else {
            let end = end_of(&all, n, |t| word(t, &PARTS) || word(t, &OTHER));
            found.push(all[n].span().byte_range().start..all[end - 1].span().byte_range().end);
            n = end;
        }
    }
    found
}

fn is(t: &TokenTree, c: char) -> bool { matches!(t, TokenTree::Punct(p) if p.as_char() == c) }

/// Where the expression ends that begins at `start`: at a comma or a word of the verifier that stands neither between the bars of a
/// quantifier or a closure nor between the angles of a type.
fn end_of(all: &[TokenTree], start: usize, word: impl Fn(&TokenTree) -> bool) -> usize {
    let (mut angles, mut bars, mut n) = (0_usize, false, start);
    while n < all.len() {
        let (t, before) = (&all[n], (n > start).then(|| &all[n - 1]));
        let word_before = |words: &[&str]| matches!(before, Some(TokenTree::Ident(i)) if words.contains(&i.to_string().as_str()));
        // Nothing is there yet that `<` could compare or `|` could join.
        let begins = match before {
            None => true,
            Some(TokenTree::Punct(p)) => !['@', '?'].contains(&p.as_char()),
            _ => word_before(&["forall", "exists", "choose", "move", "return", "else", "in"]),
        };
        let of_a_type = matches!(before, Some(TokenTree::Ident(_))) && (bars || angles > 0 || n >= start + 2 && matches!(&all[n - 2], TokenTree::Ident(i) if i == "as"));
        let many = all[n..].iter().take_while(|t| is(t, '|')).count();
        match t {
            _ if is(t, '|') && bars => bars = false,
            // `a || b`, and the verifier's `|||` before each part.
            _ if many == 3 || many == 2 && !begins => n += many - 1,
            _ if is(t, '|') && begins && angles == 0 => bars = true,
            _ if is(t, '<') && (begins || of_a_type) => angles += 1,
            _ if is(t, '>') && angles > 0 && !is(&all[n - 1], '-') && !is(&all[n - 1], '=') => angles -= 1,
            _ if !bars && angles == 0 && (is(t, ',') || word(t)) => return n.max(start + 1),
            _ => {}
        }
        n += 1;
    }
    all.len()
}

/// Of a slice, an array or a reference to one, the type of what it holds, as it is written. Whether it is one, the compiler says.
pub fn many(of: &str) -> Option<String> {
    let text = |t: &Type| t.span().source_text();
    match syn::parse_str(of).ok()? {
        Type::Slice(s) => text(&s.elem),
        Type::Array(a) => text(&a.elem),
        Type::Reference(r) => match &*r.elem {
            Type::Slice(s) => text(&s.elem),
            Type::Array(a) => text(&a.elem),
            Type::Path(p) if p.path.is_ident("str") => Some("char".into()),
            _ => None,
        },
        _ => None,
    }
}

/// The same text on one line, in which every name that is no word of the language is a raw one: the verifier has words of its own, as
/// `assume`, and would take a function of the author with such a name for it. `with` is put in the place of some words.
pub fn as_names(text: &str, with: &[(&str, &str)]) -> Option<String> {
    let tokens: TokenStream = text.parse().ok()?;
    Some(renamed(tokens, with, true).to_string())
}
/// The same with these words only, and every other name as it is.
pub fn with_words(tokens: TokenStream, with: &[(&str, &str)]) -> TokenStream { renamed(tokens, with, false) }
fn renamed(tokens: TokenStream, with: &[(&str, &str)], all: bool) -> TokenStream {
    let mut lifetime = false;
    tokens.into_iter().flat_map(|t| match (std::mem::replace(&mut lifetime, matches!(&t, TokenTree::Punct(p) if p.as_char() == '\'')), t) {
        (true, t) => t.into(),
        (_, TokenTree::Group(g)) => {
            let mut new = proc_macro2::Group::new(g.delimiter(), renamed(g.stream(), with, all));
            new.set_span(g.span());
            TokenStream::from(TokenTree::Group(new))
        }
        (_, TokenTree::Ident(i)) => {
            let word = i.to_string();
            if let Some((_, new)) = with.iter().find(|(old, _)| *old == word) {
                return new.parse().unwrap_or_else(|_| TokenTree::Ident(i).into());
            }
            // Only what is no word of the language can be a name.
            let name = all && !word.starts_with("r#") && word != "_" && syn::parse_str::<syn::Ident>(&word).is_ok();
            TokenTree::Ident(if name { proc_macro2::Ident::new_raw(&word, i.span()) } else { i }).into()
        }
        (_, t) => t.into(),
    }).collect()
}
