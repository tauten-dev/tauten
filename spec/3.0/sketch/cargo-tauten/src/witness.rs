//! A counterexample as it is written down: the value as an expression of Rust, in one form for each value, made from the
//! definitions of its types. It does not ask the product how a value prints, so two values never have one text. A type is written by
//! its full path, so a value of one type is none of another with the same name. It knows `bool`, the integers, and structs and enums
//! of those. For any other type it writes `?`, which nobody can read back.
use quote::ToTokens;
use std::collections::BTreeMap;
use syn::{Expr, Fields, Item, Type};

/// The types of the inputs of a function, and whether it takes each by reference.
pub type Inputs = [(Type, bool)];
/// The full path of each type, by the name that it has in the program of an engine.
pub type Homes = BTreeMap<String, String>;
/// Where two modules define one name, a name does not say which type is meant, and there is no path for it.
pub fn homes(table: &BTreeMap<String, String>) -> Homes {
    let name = |path: &String| path.rsplit("::").next().expect("a path has an end").to_owned();
    table.keys().filter(|path| table.keys().filter(|other| name(other) == name(path)).count() == 1).map(|path| (name(path), path.clone())).collect()
}
const INTEGERS: [(&str, i128, u128); 12] = [
    ("u8", 0, u8::MAX as u128), ("u16", 0, u16::MAX as u128), ("u32", 0, u32::MAX as u128), ("u64", 0, u64::MAX as u128), ("usize", 0, u64::MAX as u128), ("u128", 0, u128::MAX),
    ("i8", i8::MIN as i128, i8::MAX as u128), ("i16", i16::MIN as i128, i16::MAX as u128), ("i32", i32::MIN as i128, i32::MAX as u128), ("i64", i64::MIN as i128, i64::MAX as u128), ("isize", i64::MIN as i128, i64::MAX as u128), ("i128", i128::MIN, i128::MAX as u128),
];
fn name(of: &Type) -> String { of.to_token_stream().to_string() }
/// The name of a type as a part of the name of a function: `r#type` is a name, and `__written_r#type` is none.
pub fn plain(name: &str) -> &str { name.strip_prefix("r#").unwrap_or(name) }
/// The forms of a type: for each variant, or for the struct, what follows its name and its fields.
fn forms(of: &str, types: &[Item]) -> Option<Vec<(String, Fields)>> {
    types.iter().find_map(|i| match i {
        Item::Struct(s) if s.ident == of && s.generics.params.is_empty() => Some(vec![(String::new(), s.fields.clone())]),
        Item::Enum(e) if e.ident == of && e.generics.params.is_empty() => Some(e.variants.iter().map(|v| (format!("::{}", v.ident), v.fields.clone())).collect()),
        _ => None,
    })
}
/// **What the name of a type means here**: the definition that the product has by that name, and only without one a type of the
/// language. So a product's own `u8` is no integer.
enum Meaning { Product(String, Vec<(String, Fields)>), Bool, Integer(&'static (&'static str, i128, u128)), Unknown }
fn meaning(of: &Type, types: &[Item], homes: &Homes) -> Meaning {
    let of = name(of);
    if types.iter().any(|i| matches!(i, Item::Struct(syn::ItemStruct { ident, .. }) | Item::Enum(syn::ItemEnum { ident, .. }) if *ident == of)) { return homes.get(&of).zip(forms(&of, types)).map_or(Meaning::Unknown, |(home, forms)| Meaning::Product(home.clone(), forms)) }
    if of == "bool" { return Meaning::Bool }
    INTEGERS.iter().find(|(i, ..)| *i == of).map_or(Meaning::Unknown, Meaning::Integer)
}
pub fn is_bool(of: &Type, types: &[Item]) -> bool { matches!(meaning(of, types, &Homes::new()), Meaning::Bool) }
/// One form with these texts for its fields.
pub fn form(path: &str, fields: &Fields, each: &[String]) -> String {
    match fields {
        Fields::Named(f) => format!("{path} {{ {} }}", f.named.iter().zip(each).map(|(f, e)| format!("{}: {e}", f.ident.as_ref().expect("a named field"))).collect::<Vec<_>>().join(", ")),
        Fields::Unnamed(_) => format!("{path}({})", each.join(", ")),
        Fields::Unit => path.to_owned(),
    }
}

/// The functions that write the types, for the program of an engine, and the expression that writes its inputs, which it holds as `x0`, `x1` and so on.
pub fn writers(inputs: &Inputs, types: &[Item], homes: &Homes) -> (String, String) {
    let call = |ty: &Type, of: &str| match meaning(ty, types, homes) {
        Meaning::Bool => format!("format!(\"{{}}\", {of})"),
        Meaning::Integer((n, ..)) => format!("format!(\"{{}}{n}\", {of})"),
        Meaning::Product(..) => format!("__written_{}({of})", plain(&name(ty))),
        Meaning::Unknown => "::std::string::String::from(\"?\")".into(),
    };
    let mut functions = String::new();
    for (of, home, all) in types.iter().filter_map(|i| match i { Item::Struct(s) => Some(s.ident.to_string()), Item::Enum(e) => Some(e.ident.to_string()), _ => None }).filter_map(|n| Some((n.clone(), homes.get(&n)?, forms(&n, types)?))) {
        let arms: Vec<String> = all.iter().map(|(after, fields)| {
            let path = format!("{of}{after}");
            let names: Vec<String> = (0..fields.len()).map(|i| format!("field_{i}")).collect();
            let pattern = match fields {
                Fields::Named(f) => format!("{path} {{ {} }}", f.named.iter().zip(&names).map(|(f, n)| format!("{}: {n}", f.ident.as_ref().expect("a named field"))).collect::<Vec<_>>().join(", ")),
                other => form(&path, other, &names),
            };
            let holes = form(&format!("{home}{after}"), fields, &vec!["\u{1}".into(); names.len()]).replace('{', "{{").replace('}', "}}").replace('\u{1}', "{}");
            format!("{pattern} => format!({holes:?}{}),", fields.iter().zip(&names).map(|(f, n)| format!(", {}", call(&f.ty, n))).collect::<String>())
        }).collect();
        functions += &if all.is_empty() {
            // A reference to a type without values is no proof that there is none, so the match is on the value itself.
            format!("fn __written_{}(x: &{of}) -> ::std::string::String {{ match *x {{}} }}\n", plain(&of))
        } else {
            format!("fn __written_{}(x: &{of}) -> ::std::string::String {{ match x {{ {} }} }}\n", plain(&of), arms.join(" "))
        };
    }
    let whole = match inputs {
        [(ty, _)] => call(ty, "&*x0"),
        all => format!("format!(\"({})\"{})", vec!["{}"; all.len()].join(", "), all.iter().enumerate().map(|(i, (ty, _))| format!(", {}", call(ty, &format!("&*x{i}")))).collect::<String>()),
    };
    (functions, whole)
}

/// What was written down, as an expression in the program of an engine, of the types that the function has now. Nothing where it is no
/// value of them, or is not in the one form of that value.
pub fn read(written: &[u8], inputs: &Inputs, types: &[Item], homes: &Homes) -> Option<String> {
    let text = std::str::from_utf8(written).ok()?;
    let expression: Expr = syn::parse_str(text).ok()?;
    let (again, called) = match (inputs, &expression) {
        ([(ty, _)], e) => value(e, ty, types, homes)?,
        (all, Expr::Tuple(t)) if t.elems.len() == all.len() => {
            let (written, called): (Vec<_>, Vec<_>) = t.elems.iter().zip(all).map(|(e, (ty, _))| value(e, ty, types, homes)).collect::<Option<Vec<_>>>()?.into_iter().unzip();
            (format!("({})", written.join(", ")), format!("({})", called.join(", ")))
        }
        _ => return None,
    };
    (again == text).then_some(called)
}
/// A value as it is written down, and as the program of an engine has it: there the types are called by their names.
fn value(e: &Expr, of: &Type, types: &[Item], homes: &Homes) -> Option<(String, String)> {
    let twice = |text: String| (text.clone(), text);
    let (home, forms) = match meaning(of, types, homes) { Meaning::Product(home, forms) => (home, forms), Meaning::Unknown => return None,
        Meaning::Bool => return match e { Expr::Lit(syn::ExprLit { lit: syn::Lit::Bool(b), .. }) => Some(twice(b.value.to_string())), _ => None },
        Meaning::Integer((of, low, high)) => {
        let (negative, e) = match e { Expr::Unary(syn::ExprUnary { op: syn::UnOp::Neg(_), expr, .. }) => (true, &**expr), e => (false, e) };
        let Expr::Lit(syn::ExprLit { lit: syn::Lit::Int(n), .. }) = e else { return None };
        let size: u128 = n.base10_parse().ok()?;
        let fits = if negative { size != 0 && size <= low.unsigned_abs() } else { size <= *high };
        // A number of another type is written in another way, which `read` refuses.
        return fits.then(|| twice(format!("{}{size}{of}", if negative { "-" } else { "" })));
    } };
    let squeeze = |p: &syn::Path| p.to_token_stream().to_string().replace(' ', "");
    forms.iter().find_map(|(after, fields)| {
        let path = format!("{home}{after}");
        let each: Vec<&Expr> = match (fields, e) {
            (Fields::Unit, Expr::Path(p)) if squeeze(&p.path) == path => vec![],
            (Fields::Unnamed(f), Expr::Call(c)) if matches!(&*c.func, Expr::Path(p) if squeeze(&p.path) == path) && c.args.len() == f.unnamed.len() => c.args.iter().collect(),
            (Fields::Named(f), Expr::Struct(s)) if squeeze(&s.path) == path && s.rest.is_none() && s.fields.len() == f.named.len()
                && s.fields.iter().zip(&f.named).all(|(a, b)| matches!(&a.member, syn::Member::Named(n) if Some(n) == b.ident.as_ref())) => s.fields.iter().map(|f| &f.expr).collect(),
            _ => return None,
        };
        let (written, called): (Vec<_>, Vec<_>) = each.iter().zip(fields).map(|(e, f)| value(e, &f.ty, types, homes)).collect::<Option<Vec<_>>>()?.into_iter().unzip();
        Some((form(&path, fields, &written), form(&format!("{}{after}", name(of)), fields, &called)))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn types(text: &str) -> Vec<Item> { syn::parse_file(text).unwrap().items }
    fn of(t: &str) -> Vec<(Type, bool)> { vec![(syn::parse_str::<Type>(t).unwrap(), false)] }
    fn at(homes: &[(&str, &str)]) -> Homes { homes.iter().map(|(n, p)| ((*n).into(), (*p).into())).collect() }
    #[test]
    fn one_text_for_each_value_and_it_is_read_back() {
        let types = types("struct D { a: bool, n: i8 } enum C { Red, Mix(bool, D) } struct U;");
        let homes = at(&[("D", "crate::D"), ("C", "crate::m::C"), ("U", "crate::U")]);
        for (ty, text, called) in [("D", "crate::D { a: true, n: -128i8 }", "D { a: true, n: -128i8 }"), ("C", "crate::m::C::Red", "C::Red"), ("C", "crate::m::C::Mix(false, crate::D { a: false, n: 0i8 })", "C::Mix(false, D { a: false, n: 0i8 })"), ("U", "crate::U", "U"), ("u64", "18446744073709551615u64", "18446744073709551615u64")] {
            assert_eq!(read(text.as_bytes(), &of(ty), &types, &homes).as_deref(), Some(called));
        }
        // Another form of the same value, a value of another type, one that does not fit, and the texts that `Debug` had.
        for (ty, text) in [("D", "crate::D { n: 1i8, a: true }"), ("D", "crate::D { a: true, n: 1 }"), ("D", "crate::D { a: true, n: 128i8 }"), ("D", "crate::D { a: true, n: -0i8 }"), ("C", "Red"), ("C", "crate::m::C::Blue"), ("C", "crate::m::C::Mix(true)"), ("Other", "?"), ("Other", "Other"), ("bool", "1u8"), ("u8", "1u16")] {
            assert_eq!(read(text.as_bytes(), &of(ty), &types, &homes), None, "{text}");
        }
        // The right value and the right parts, and still not the one text of it.
        for text in ["crate::D { a: true, n: 0x1i8 }", "crate::D { a: true, n: 01i8 }", "crate::D{a:true,n:1i8}", "crate::D { a: true, n: 1i8, }", " crate::D { a: true, n: 1i8 }"] {
            assert_eq!(read(text.as_bytes(), &of("D"), &types, &homes), None, "{text}");
        }
        // The name is that of a product's type that the tool cannot write, and not of the integer.
        assert_eq!(read(b"1u8", &of("u8"), &self::types("struct u8<T = bool>(T);"), &at(&[("u8", "crate::u8")])), None);
        assert_eq!(read(b"1u8", &of("u8"), &types, &homes).as_deref(), Some("1u8"));
        let two = [of("bool"), of("C")].concat();
        assert_eq!(read(b"(true, crate::m::C::Red)", &two, &types, &homes).as_deref(), Some("(true, C::Red)"));
    }
    /// The name alone, and the same name in another module, are other values. Where both modules have it, nobody knows which one a name means.
    #[test]
    fn a_type_is_its_full_path() {
        let (types, text) = (types("enum C { Red }"), b"crate::a::C::Red");
        let table = |paths: &[&str]| homes(&paths.iter().map(|p| ((*p).to_owned(), String::new())).collect());
        assert_eq!(read(text, &of("C"), &types, &table(&["crate::a::C", "crate::a::f"])).as_deref(), Some("C::Red"));
        assert_eq!(read(b"C::Red", &of("C"), &types, &table(&["crate::a::C"])), None);
        assert_eq!(read(text, &of("C"), &types, &table(&["crate::b::C"])), None);
        assert_eq!(read(text, &of("C"), &types, &table(&["crate::a::C", "crate::b::C"])), None);
        assert!(writers(&of("C"), &types, &table(&["crate::a::C", "crate::b::C"])).1.contains('?'));
    }
}
