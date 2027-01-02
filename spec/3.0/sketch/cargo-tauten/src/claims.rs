//! From the facts to what is owed.
use crate::key::Part;
use crate::policy::{Class, Engine, Kind, Policy, Tier, default_min, one_draw, own_tasks};
use sketch_facts::{Role, UnitFacts, hash_of};
use std::collections::BTreeSet;
use tauten::design::{Data, verdict::{ClaimId, Coverage, Hash256, Minimum, Obligation, RunError}};

/// One claim of the tree. The claims do not depend on the tier; what is owed for one does.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Claim {
    pub id: ClaimId,
    /// The name of `id`, which is the key of the claim's entries in the manifest.
    pub name: String,
    pub kind: Kind,
    pub allows: BTreeSet<String>,
    pub gives: Option<String>,
    pub roots: Vec<(Part, String)>,
    /// The statement with what it refers to; the types of the inputs; what makes inputs.
    pub meaning: Hash256,
    pub domain: Hash256,
    pub generator: Hash256,
}
impl Claim {
    pub fn minimum(&self, tier: Tier) -> Minimum { default_min(&self.kind, &self.allows, tier) }
    pub fn owed(&self, tier: Tier) -> Obligation { Obligation { claim: self.id.clone(), minimum: self.minimum(tier) } }
    /// The tasks of a tier are its own and those of every tier before it. `Judge.Tiers.tasksAt`.
    pub fn tasks(&self, tier: Tier) -> Vec<(Tier, Engine, bool)> { tier.up_to().flat_map(|t| own_tasks(&self.kind, t).into_iter().map(move |(e, fresh)| (t, e, fresh))).collect() }
}

/// Every claim of the unit, and what is wrong with what was written: a subject without a law, and an outcome without a
/// case. That a function is no subject because nothing is stated about it is for the reader to find.
pub fn derive(facts: &UnitFacts, policy: &Policy, seed: crate::key::Seed) -> (Vec<Claim>, Vec<RunError>) {
    let (mut claims, mut wrong) = (vec![], vec![]);
    let subjects: BTreeSet<&str> = facts.statements.iter().map(|s| s.of.as_str()).collect();
    for subject in subjects {
        let Some(item) = facts.items.get(subject) else { wrong.push(RunError(format!("{subject}: a statement is about it, and it is not there"))); continue };
        let of = |role| facts.statements.iter().filter(move |s| s.of == subject && s.role == role);
        if of(Role::Law).next().is_none() { wrong.push(RunError(format!("{subject}: no law"))); }
        let types: Vec<String> = item.inputs.iter().map(|t| t.trim_start_matches('&').trim().to_owned()).collect();
        let domain = hash_of(&(&types, facts.cone(types.iter().map(String::as_str))));
        // Without a generator of its own, a claim's inputs are made from their types.
        let made_by: Vec<String> = of(Role::Generator).map(|g| g.name.clone()).collect();
        let generator = hash_of(&(&made_by, domain.0, facts.cone(made_by.iter().map(String::as_str))));
        let part = |part, names: Vec<String>| names.into_iter().map(move |n| (part, n)).collect::<Vec<_>>();
        let known = |t: &&String| facts.items.contains_key(*t);
        let base = || [part(Part::Subject, vec![subject.into()]), part(Part::Invariant, types.iter().filter(known).cloned().collect())].concat();
        let laws = || of(Role::Law).map(|l| l.name.clone()).collect::<Vec<_>>();
        let claim = |kind_name: &str, statement: &str, gives: Option<String>, roots: Vec<(Part, String)>, kind: &dyn Fn(Hash256) -> Kind, allows: BTreeSet<String>| {
            let stated: Vec<&str> = roots.iter().filter(|(p, _)| !matches!(p, Part::Subject | Part::Generator)).map(|(_, n)| n.as_str()).collect();
            let meaning = hash_of(&(kind_name, &gives, facts.cone(stated)));
            let id = ClaimId { kind: kind_name.into(), subject: subject.into(), statement: statement.into() };
            Claim { name: id.name(), id, kind: kind(meaning), allows, gives, roots, meaning, domain, generator }
        };
        for law in of(Role::Law) {
            let roots = [base(), part(Part::Law, vec![law.name.clone()]), part(Part::Generator, made_by.clone())].concat();
            let draws = |_| {
                let seed = seed(facts, "law", &[], &roots, 0);
                let draws = Coverage::Sampled { n: policy.samples, generator, seed };
                match policy.class { Class::Law => Kind::Law(draws), Class::Decision => Kind::Decision(draws), Class::Own => Kind::Own(draws) }
            };
            claims.push(claim("law", &law.name, None, roots.clone(), &draws, Engine::Verifier.assumes()));
        }
        for case in of(Role::Case) {
            let Some(gives) = &case.gives else { wrong.push(RunError(format!("{}: a case says what it `gives`", case.name))); continue };
            // That each name in it is a value, and not a new variable, is for the compiler to say: `engines::program`.
            if !syn::parse_str(gives).is_ok_and(|e| is_a_value(&e)) { wrong.push(RunError(format!("{}: `gives = {gives}` is not one value", case.name))); continue }
            let roots = [base(), part(Part::Case, vec![case.name.clone()])].concat();
            // The laws are in both: a case shows that the function gives the outcome, and that no law rejects the answer.
            let roots = [roots, part(Part::Law, laws()), part(Part::Outcome, case.refers.iter().cloned().collect())].concat();
            claims.push(claim("case", &case.name, case.gives.clone(), roots.clone(), &|_| Kind::Case(one_draw(hash_of(&facts.cone([case.name.as_str()])))), BTreeSet::new()));
            claims.push(claim("answers", &case.name, case.gives.clone(), roots, &|_| Kind::EveryAnswer, BTreeSet::new()));
        }
        // Every outcome is given by some case. A type with many values has no list, and its law's partings are the rule.
        let outcomes = crate::engines::listed(&item.output, &facts.cone([item.output.as_str()])).unwrap_or_else(|why| { wrong.push(RunError(format!("{subject}: {why}"))); vec![] });
        for outcome in outcomes {
            if !of(Role::Case).any(|c| c.gives.as_deref().is_some_and(|g| squeeze(g) == squeeze(&outcome))) { wrong.push(RunError(format!("{subject}: no case gives `{outcome}`"))); }
        }
    }
    (claims, wrong)
}
/// Is it written as one value: names, literals and what is built of them? A pattern can be more, such as `_` or `A | B`.
fn is_a_value(e: &syn::Expr) -> bool {
    use syn::Expr::*;
    match e {
        Lit(_) | Path(_) => true,
        Unary(u) => matches!((&u.op, &*u.expr), (syn::UnOp::Neg(_), Lit(_))),
        Paren(p) => is_a_value(&p.expr),
        Reference(r) => is_a_value(&r.expr),
        Tuple(t) => t.elems.iter().all(is_a_value),
        Array(a) => a.elems.iter().all(is_a_value),
        Call(c) => matches!(&*c.func, Path(_)) && c.args.iter().all(is_a_value),
        Struct(s) => s.rest.is_none() && s.fields.iter().all(|f| is_a_value(&f.expr)),
        _ => false,
    }
}
fn squeeze(text: &str) -> String { text.split_whitespace().collect() }

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn an_outcome_is_one_value() {
        let is = |text: &str| is_a_value(&syn::parse_str(text).unwrap());
        for one in ["A", "m::A", "true", "-1i8", "(A)", "&A", "(1, A)", "()", "[1, 2]", "Ok(A)", "S { a: 1, b: Ok(A) }", "S {}"] { assert!(is(one), "{one}"); }
        for other in ["_", "A | B", "!A", "-A", "(_)", "&_", "(1, _)", "[1, _]", "Ok(_)", "(|x| x)(1)", "S { a: _ }", "S { a: 1, ..s }", "1..2", "m!()"] { assert!(!is(other), "{other}"); }
    }
    #[test]
    fn a_case_says_what_the_function_gives() {
        let files = crate::site::files_of("draft");
        let policy = Policy::read(files["tauten.toml"].as_bytes()).unwrap();
        let facts = |gives: &str| sketch_facts::read(&[("a.rs".to_owned(), format!("fn f(x: bool) -> u8 {{ 1 }} #[tauten::law(of = f)] fn l(x: &bool, y: &u8) -> bool {{ true }} #[tauten::case(of = f{gives})] fn c() -> bool {{ true }}"))].into(), crate::site::build("t")).unwrap();
        let wrong = |gives: &str| derive(&facts(gives), &policy, crate::key::seed).1;
        assert_eq!(wrong(", gives = 1"), []);
        // A list of outcomes that is too long to write is refused, and not taken for a type without a list.
        let mut long = "struct Z0;".to_owned();
        for n in 1..=14 { long += &format!("struct Z{n}(Z{0}, Z{0});", n - 1); }
        let text = format!("{long} struct Long(Z14, {}); fn f(x: bool) -> Long {{ loop {{}} }} #[tauten::law(of = f)] fn l(x: &bool, y: &Long) -> bool {{ true }}", ["bool"; 12].join(", "));
        let refused = derive(&sketch_facts::read(&[("a.rs".to_owned(), text)].into(), crate::site::build("t")).unwrap(), &policy, crate::key::seed).1;
        assert!(refused.len() == 1 && refused[0].0.contains("more than 1048576 bytes"), "{refused:?}");
        assert_eq!(wrong(""), [RunError("c: a case says what it `gives`".into())]);
    }
}
