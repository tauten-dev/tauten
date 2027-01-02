//! The order of the entries: it is the one of the tables, reflexive and transitive, on generated values of each kind.
mod draw;
mod model;
use draw::*;
use tauten_ratchet::*;
use tauten_verdict::coverage::Points;
use tauten_verdict::verdict::{Base, ClaimId, Evidence, Green, Minimum, Purpose};

const SEED: u64 = 20_270_103;
const VALUES: usize = 60;

/// The order is not public. Under each key it is asked as a caller asks it: a baseline that holds the one entry, and the count of a run that
/// states or shows the other.
#[test]
fn the_order_is_that_of_the_tables() {
    let mut d = Draw(SEED);
    let mut all = keys();
    all.push(Key::Shown(claim(1)));
    for key in all {
        let name = model::key(&key).0;
        // A manifest around each value. Nothing was drawn for a promise that admits no base, for no run shows it.
        let around = |e: &Option<Entry>| {
            let (mut list, mut shown) = (vec![], vec![]);
            let law = |c: &ClaimId, meaning| (Key::Promise(c.clone()), Entry::Promise(Promise { meaning, ..promise(Minimum::Structural) }));
            let proof = |c: &ClaimId| EVERY_BASE.map(|b| (c.clone(), Purpose::Show, held(cover(Points::All), b, &[]))).to_vec();
            match (&key, e) {
                (Key::Promise(c), Some(Entry::Promise(p))) => {
                    if *p.minimum.minimum() == Minimum::Waived { list.push((Key::Waiver(c.clone()), Entry::Waiver { meaning: p.meaning, content: h(1) })) }
                    shown = proof(c);
                }
                (Key::Shown(c), e) => {
                    list.push(law(c, h(1)));
                    if let Some(Entry::Shown(s)) = e { shown = s.list().iter().map(|e| (c.clone(), Purpose::Show, e.clone())).collect() }
                }
                (Key::Waiver(c), Some(Entry::Waiver { meaning, .. })) => list.push(law(c, *meaning)),
                (_, Some(Entry::Relaxation { of: Some(p), .. })) => list.push(law(&p.claim, p.meaning)),
                _ => {}
            }
            if let (Some(e), false) = (e, matches!(key, Key::Shown(_))) { list.push((key.clone(), e.clone())) }
            (list, shown)
        };
        let mergeable = |e: &Entry| !matches!(e, Entry::Promise(p) if matches!(p.minimum.minimum(), Minimum::Need { bases, .. } if bases.is_empty()));
        let values: Vec<Option<Entry>> = std::iter::repeat_with(|| d.entry(&key)).filter(mergeable).take(VALUES).map(Some).chain([None]).collect();
        let seen: Vec<Option<model::E>> = values.iter().map(|v| v.as_ref().map(model::entry)).collect();
        let n = values.len();
        let runs: Vec<(Stated, [Green; 2])> = values.iter().map(|v| {
            let (list, shown) = around(v);
            (Stated::checked(h(1), list).unwrap_or_else(|_| panic!("a flaw")), [1, 2].map(|run| green(&header(run, 1), &shown)))
        }).collect();
        let baselines: Vec<Baseline> = runs.iter().map(|(files, greens)| {
            let mut b = Baseline::first();
            let reads: Vec<Read> = b.count(&header(1, 1), &greens[0], files, &[]).unwrap_or_else(|_| panic!("no count")).unread().iter().map(Loss::acknowledge).collect();
            assert!(b.merge(&header(1, 1), &greens[0], files, &reads).is_ok());
            b
        }).collect();
        // Is the first at least as tight as the second? It is if it is not counted, and the mark of a loss says the other direction.
        let mut order = vec![vec![false; n]; n];
        let mut marks = vec![];
        for (then, b) in baselines.iter().enumerate() {
            assert!(b.at(&key).map(model::entry) == seen[then]);
            for (now, (files, greens)) in runs.iter().enumerate() {
                let count = b.count(&header(2, 1), &greens[1], files, &[]).unwrap_or_else(|_| panic!("no count"));
                let loss = count.unread().iter().find(|l| l.change().key == key);
                order[now][then] = loss.is_none();
                if let Some(l) = loss { marks.push((then, now, l.mark() == Mark::Looser)) }
            }
        }
        for (a, b, looser) in marks { assert_eq!(order[a][b], looser, "{name}: a mark") }
        let (mut both_ways, mut neither, mut chains) = (0, 0, 0);
        for a in 0..n {
            assert!(order[a][a], "{name}: not reflexive");
            for b in 0..n {
                assert_eq!(order[a][b], model::held(seen[a].as_ref(), seen[b].as_ref()), "{name}: {:?} against {:?}", seen[a], seen[b]);
                assert!(!(order[a][b] && order[b][a]) || seen[a] == seen[b], "{name}: two that say other things are each as tight");
                both_ways += u32::from(seen[a] != seen[b] && order[a][b]);
                neither += u32::from(!order[a][b] && !order[b][a]);
                for c in (0..n).filter(|_| order[a][b]) {
                    assert!(!order[b][c] || order[a][c], "{name}: not transitive");
                    chains += u32::from(order[b][c] && seen[a] != seen[b] && seen[b] != seen[c]);
                }
            }
        }
        println!("{name}: {both_ways} pairs in order, {neither} that cannot be compared, {chains} chains of three");
        assert!(both_ways > 0, "{name}: nothing is tighter than anything");
        assert!(neither > 0 || matches!(key, Key::Seconds(_)), "{name}: everything can be compared");
    }
}
/// The id of a baseline after one merge of these entries, in run 1 of tree 1, with everything read.
fn id(list: Vec<(Key, Entry)>, shown: &[(ClaimId, Purpose, Evidence)]) -> [u8; 32] { id_of(1, 1, list, shown) }
fn id_of(run: u8, tree: u8, list: Vec<(Key, Entry)>, shown: &[(ClaimId, Purpose, Evidence)]) -> [u8; 32] {
    let (h, mut b) = (header(run, tree), Baseline::first());
    let (g, s) = (green(&h, shown), Stated::checked(h.tree, list).unwrap_or_else(|_| panic!("a flaw")));
    let reads: Vec<Read> = b.count(&h, &g, &s, &[]).unwrap_or_else(|_| panic!("no count")).unread().iter().map(Loss::acknowledge).collect();
    assert!(b.merge(&h, &g, &s, &reads).is_ok());
    b.id().0
}
/// Each field of an entry changed alone, with the rest as it was, gives another id.
#[test]
fn each_field_alone_is_in_an_id() {
    let sampled = |n, generator, seed| Points::Sampled { n, generator: h(generator), seed };
    let bounded = |size, domain| Points::Bounded { size, domain: h(domain) };
    let covers = [sampled(2, 1, 1), sampled(3, 1, 1), sampled(2, 2, 1), sampled(2, 1, 2), bounded(2, 1), bounded(3, 1), bounded(2, 2), Points::Replayed(set(&[1])), Points::Replayed(set(&[2])), Points::Replayed(set(&[1, 2])), Points::All];
    let mut ids = vec![];
    // What was shown, for a promise that asks for nothing of it.
    let plain = || vec![(Key::Promise(claim(1)), Entry::Promise(promise(Minimum::Structural)))];
    for c in covers.clone() { ids.push(id(plain(), &[(claim(1), Purpose::Show, held(cover(c), Base::Sampler, &[1]))])) }
    for (base, assumes) in [(Base::Explorer, &[1][..]), (Base::Sampler, &[2]), (Base::Sampler, &[])] { ids.push(id(plain(), &[(claim(1), Purpose::Show, held(draws(2), base, assumes))])) }
    // The promise, field by field. What is shown is the same for all of them, and meets each.
    let proof = [(claim(1), Purpose::Show, held(cover(Points::All), Base::Verifier, &[]))];
    let of = |p: Promise| id(vec![(Key::Promise(claim(1)), Entry::Promise(p))], &proof);
    let need = |c, bases: &[Base], assumes: &[u8]| Minimum::Need { cover: cover(c), bases: bases.to_vec(), assumes: set(assumes) };
    for c in covers { ids.push(of(promise(need(c, &[Base::Verifier], &[1])))) }
    ids.extend([of(promise(need(Points::All, &[Base::Verifier, Base::Kernel], &[1]))), of(promise(need(Points::All, &[Base::Verifier], &[2])))]);
    let p = || promise(Minimum::Structural);
    ids.extend([of(p()), of(Promise { meaning: h(2), ..p() }), of(Promise { domain: h(2), ..p() }), of(Promise { generator: h(2), ..p() })]);
    for (names, commands, steps) in [(2, 1, 1), (1, 2, 1), (1, 1, 2)] { ids.push(of(Promise { bounds: Bounds { names, commands, steps }, ..p() })) }
    // The key, and the values that are no more than one thing.
    let fixed = || Entry::Fixed(h(1));
    let c = |kind, subject, statement| ClaimId { kind: h(kind), subject: h(subject), statement: h(statement) };
    for k in [c(1, 1, 1), c(2, 1, 1), c(1, 2, 1), c(1, 1, 2)] { ids.extend([id(vec![(Key::Tasks(k.clone()), Entry::Tasks(set(&[1])))], &[]), id(vec![(Key::Promise(k.clone()), Entry::Promise(promise(Minimum::Structural)))], &[])]) }
    let law = |n| (Key::Promise(claim(n)), Entry::Promise(promise(Minimum::Structural)));
    let of = |n, meaning| Entry::Relaxation { of: Some(Promised { claim: claim(n), meaning: h(meaning) }), content: h(1) };
    for e in [waiver(), Entry::Waiver { meaning: h(1), content: h(2) }] { ids.push(id(vec![law(3), law(4), (Key::Waiver(claim(3)), e)], &[])) }
    for (k, e) in [(1, of(3, 1)), (2, of(3, 1)), (1, of(4, 1)), (1, relaxation(1))] { ids.push(id(vec![law(3), law(4), (Key::Relaxation(h(k)), e)], &[])) }
    for e in [Floor::Waived, Floor::Structural, Floor::Need { amount: Amount::All, bases: bases(&[Base::Kernel]) }, Floor::Need { amount: Amount::Draws { more: 1 }, bases: bases(&[Base::Kernel]) }, Floor::Need { amount: Amount::Bound(1), bases: bases(&[Base::Kernel]) },
        Floor::Need { amount: Amount::Bound(2), bases: bases(&[Base::Kernel]) }, Floor::Need { amount: Amount::Draws { more: 2 }, bases: bases(&[Base::Kernel]) }, Floor::Need { amount: Amount::All, bases: bases(&[Base::Verifier]) }] {
        ids.push(id(vec![(Key::Floor(ClaimKind::Law, Tier::B), Entry::Floor(e))], &[]));
    }
    for (k, t) in [(ClaimKind::Case, Tier::B), (ClaimKind::Law, Tier::C)] { ids.push(id(vec![(Key::Floor(k, t), Entry::Floor(Floor::Waived))], &[])) }
    for k in [Key::Pin(h(1)), Key::Pin(h(2)), Key::Gate(h(1)), Key::Gate(h(2)), Key::Objective(h(1)), Key::Objective(h(2)), Key::Rest] { ids.push(id(vec![(k, fixed())], &[])) }
    for (s, b) in [(Strength::Sampled, Base::Kernel), (Strength::Explored, Base::Kernel), (Strength::Sampled, Base::Rule)] { ids.push(id(vec![(Key::Admits(s), Entry::Admits(bases(&[b])))], &[])) }
    for (t, n) in [(Tier::A, 1), (Tier::B, 1), (Tier::A, 2)] { ids.push(id(vec![(Key::Seconds(t), Entry::Seconds(n))], &[])) }
    for (n, e) in [(1, 1), (2, 1), (1, 2)] { ids.extend([id(vec![(Key::Budget(h(n)), Entry::Budget(set(&[e])))], &[]), id(vec![(Key::Relaxation(h(n)), relaxation(e))], &[])]) }
    ids.extend([id(vec![(Key::Pin(h(1)), Entry::Fixed(h(2)))], &[]), id(vec![], &[]), id_of(2, 1, vec![], &[]), id_of(1, 2, vec![], &[])]);
    println!("{} histories of one merge", ids.len());
    for (i, a) in ids.iter().enumerate() { for (j, b) in ids[..i].iter().enumerate() { assert!(a != b, "the histories {j} and {i} have one id") } }
}
