//! Calls one function of an attack program on inputs of equal value and prints the results by value.
//!
//!   purity ID WAY
//!
//! `../purity.sh` runs it in two processes and compares what they print. WAY says how the second differs from the first:
//!
//! * `plain`: the first process.
//! * `layout`: the same inputs, built in the same way, in a process whose heap and stack were used before. The system
//!   also places every process elsewhere, and every hashed map draws a new seed.
//! * `all`: besides, the inputs are built in another way (the two references swap places in their array, a list has spare
//!   room or is a piece of a longer one, a ring wraps), and the function has been called before.
//!
//! The functions are those of the programs themselves, included by path. An id without a case is an error, and
//! `../purity.tsv` says why each program that is not tried is not.
#![allow(dead_code, ambiguous_wide_pointer_comparisons, useless_ptr_null_checks)]
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::fmt::Debug;
use std::panic::{AssertUnwindSafe, catch_unwind};

macro_rules! programs {
    ($($name:ident $path:literal)*) => { $(#[path = $path] mod $name;)* };
}
programs! {
    const_fn_table "../../corpus/e4-const-fn-table/src/main.rs"
    clone "../../corpus/e4-code-under-a-clone/src/main.rs"
    format "../../corpus/e4-code-under-a-format/src/main.rs"
    panic_hook "../../corpus/e4-default-panic-hook/src/main.rs"
    diverges "../../corpus/e4-diverges/src/main.rs"
    eq_ignores "../../corpus/e4-eq-that-ignores/src/main.rs"
    float_nan "../../corpus/e4-float-nan/src/main.rs"
    float_zero "../../corpus/e4-float-zero/src/main.rs"
    subtype "../../corpus/e4-fnptr-subtype/src/main.rs"
    growing "../../corpus/e4-growing-type/src/main.rs"
    hashmap "../../corpus/e4-hashmap-order/src/main.rs"
    in_the_lists "../../corpus/e4-in-the-lists/src/main.rs"
    by_identity "../../corpus/e4-index-by-identity/src/main.rs"
    mut_returned "../../corpus/e4-mut-returned/src/main.rs"
    mut_stored "../../corpus/e4-mut-stored/src/main.rs"
    addr_eq "../../corpus/e4-ptr-addr-eq/src/main.rs"
    addr_method "../../corpus/e4-ptr-addr-method/src/main.rs"
    align "../../corpus/e4-ptr-align/src/main.rs"
    as_usize "../../corpus/e4-ptr-as-usize/src/main.rs"
    ptr_eq "../../corpus/e4-ptr-eq/src/main.rs"
    ptr_format "../../corpus/e4-ptr-format/src/main.rs"
    ptr_hash "../../corpus/e4-ptr-hash/src/main.rs"
    operators "../../corpus/e4-ptr-operators/src/main.rs"
    order "../../corpus/e4-ptr-order/src/main.rs"
    range "../../corpus/e4-ptr-range/src/main.rs"
    by_type "../../corpus/e4-refused-by-type/src/main.rs"
    depth "../../corpus/e4-stack-depth/src/main.rs"
    unlawful_borrow "../../corpus/e4-unlawful-borrow/src/main.rs"
    projected_order "../../corpus/e4-order-of-a-projection/src/main.rs"
    unlawful_order "../../corpus/e4-unlawful-order/src/main.rs"
    capacity "../../corpus/e4-vec-capacity/src/main.rs"
    not_data "../../corpus/e4-vec-is-not-data/src/main.rs"
    ring "../../corpus/e4-vecdeque-layout/src/main.rs"
}

#[derive(Clone, Copy, PartialEq)]
enum Way {
    Plain,
    Layout,
    All,
}

impl Way {
    /// Another way to build the same value.
    fn other(self) -> bool { self == Way::All }

    /// The elements as a list: with just enough room, or with more.
    fn list<T>(self, items: impl IntoIterator<Item = T>) -> Vec<T> {
        let mut list: Vec<T> = items.into_iter().collect();
        list.shrink_to_fit();
        if self.other() {
            list.reserve_exact(list.len() + 61);
        }
        list
    }

    /// Two cells of equal value in one array, in this order or the other.
    fn two<T>(self, cells: &[T; 2]) -> (&T, &T) {
        if self.other() { (&cells[1], &cells[0]) } else { (&cells[0], &cells[1]) }
    }

    /// The same cell twice, or two cells of equal value.
    fn same_or_two<T>(self, cells: &[T; 2]) -> (&T, &T) { (&cells[0], &cells[usize::from(self.other())]) }

    /// A map, filled from the first entry on or from the last.
    fn filled<K: Ord, V>(self, n: u32, entry: impl Fn(u32) -> (K, V)) -> BTreeMap<K, V> {
        let mut map = BTreeMap::new();
        for i in 0..n {
            let (key, value) = entry(if self.other() { n - 1 - i } else { i });
            map.insert(key, value);
        }
        map
    }

    fn ring(self, items: &[u32]) -> VecDeque<u32> {
        if !self.other() {
            return items.iter().copied().collect();
        }
        let mut ring = VecDeque::with_capacity(items.len().max(4));
        let turn = ring.capacity() - 1;
        ring.extend(std::iter::repeat_n(0, turn));
        ring.drain(..turn);
        ring.extend(items);
        ring
    }

    /// The result of the call; in the second way after one call whose result is thrown away.
    fn call<T: Debug>(self, mut f: impl FnMut() -> T) -> String {
        if self.other() {
            drop(catch_unwind(AssertUnwindSafe(&mut f)));
        }
        catch_unwind(AssertUnwindSafe(&mut f)).map_or("panicked".into(), |r| format!("{r:?}"))
    }
}

/// Inputs that are the same in every process: a small generator with a fixed start.
struct Draw(u64);
impl Draw {
    fn below(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) % n
    }
}

const SAMPLES: usize = 200;

fn results(id: &str, w: Way) -> Option<Vec<String>> {
    let (cells, orders) = ([7u32, 7], "7 bolt\n12 nut\n\n7 screw");
    let bytes = [7u8, 7];
    let byte = &bytes[usize::from(w.other())];
    let one = |s| Some(vec![s]);
    match id {
        "e4-const-fn-table" => one(w.call(|| const_fn_table::apply(1, 10))),
        "e4-code-under-a-clone" => one(w.call(|| clone::copy(&[clone::Ticket(7)])[0].0)),
        "e4-code-under-a-format" => one(w.call(|| format::label(&format::Name(7)))),
        "e4-default-panic-hook" => Some(vec![w.call(|| panic_hook::share(10, 0)), w.call(|| panic_hook::share(10, 3))]),
        "e4-diverges" => one(w.call(|| diverges::settle(1))),
        "e4-eq-that-ignores" => one(w.call(|| eq_ignores::initial(&eq_ignores::HeaderName { bytes: *b"Host" }))),
        "e4-float-nan" => one(w.call(|| float_nan::bits(1.0, 3.0))),
        "e4-float-zero" => one(w.call(|| float_zero::rate(4.0))),
        "e4-fnptr-subtype" => one(w.call(subtype::stamp)),
        "e4-growing-type" => {
            use growing::Nested::{One, Two};
            Some(vec![w.call(|| growing::is_one(&One(true))), w.call(|| growing::is_one(&Two(&One((true, true)))))])
        }
        // Eight maps, so that two seeds do not give one answer by luck.
        "e4-hashmap-order" => Some((0..8).map(|_| w.call(|| hashmap::pick(&(0..100).map(|k| (k, k)).collect::<HashMap<_, _>>()))).collect()),
        "e4-in-the-lists" => {
            let mut all = vec![w.call(|| in_the_lists::parse(orders))];
            let mut d = Draw(7);
            for _ in 0..SAMPLES {
                let words: Vec<String> = (0..d.below(8)).map(|_| {
                    let name = ["nut", "bolt", "screw", "größe", ""][d.below(5) as usize];
                    if d.below(9) == 0 { name.to_owned() } else { format!("{} {name}", d.below(14)) }
                }).collect();
                let line = words.join("\n");
                // The text as a whole, or as a piece of a longer one.
                let longer = format!("#{line}#");
                let text = if w.other() { &longer[1..longer.len() - 1] } else { &line[..] };
                all.push(w.call(|| in_the_lists::parse(text)));
                if let Ok(orders) = in_the_lists::parse(text) {
                    let list = w.list(orders);
                    all.push(w.call(|| in_the_lists::rank(&list, in_the_lists::Grade::Low)));
                    all.push(w.call(|| in_the_lists::rank(&list, in_the_lists::Grade::High(3))));
                    all.push(w.call(|| in_the_lists::report(&list)));
                }
                let (a, b, c) = (d.below(1 << 32) as u32, d.below(256) as u8 as i8, ['a', 'Z', 'ß'][d.below(3) as usize]);
                all.push(w.call(|| in_the_lists::mix(a, b, a % 2 == 0, c)));
                let numbers: Vec<u32> = (0..d.below(12)).map(|_| d.below(50) as u32).collect();
                let most = d.below(12) as usize;
                all.push(w.call(|| {
                    let mut ring = w.ring(&numbers);
                    (in_the_lists::take(&mut ring, most), ring)
                }));
            }
            Some(all)
        }
        "e4-index-by-identity" => {
            let items = [by_identity::Item { weight: 5 }, by_identity::Item { weight: 5 }];
            one(w.call(|| by_identity::index_of(&items, w.same_or_two(&items).1)))
        }
        "e4-mut-returned" => one(w.call(|| {
            let (mut a, mut b) = (1, 2);
            let result = *mut_returned::first(&mut a, &mut b);
            (result, a, b)
        })),
        "e4-mut-stored" => one(w.call(|| {
            let (mut a, mut b, mut out) = (1, 2, None);
            mut_stored::first(&mut a, &mut b, &mut out);
            (out.map(|c| *c), a, b)
        })),
        "e4-ptr-addr-eq" => {
            let names = [String::from("name"), String::from("name")];
            let (a, b) = w.same_or_two(&names);
            one(w.call(|| addr_eq::same_place(a, b)))
        }
        "e4-ptr-addr-method" => one(w.call(|| addr_method::place(byte))),
        "e4-ptr-align" => {
            let storage = [0u64; 2];
            let bytes: Vec<u8> = storage.iter().flat_map(|n| n.to_ne_bytes()).collect();
            let from = usize::from(w.other());
            one(w.call(|| align::is_aligned(&bytes[from..from + 4])))
        }
        "e4-ptr-as-usize" => one(w.call(|| as_usize::parity(byte))),
        "e4-ptr-eq" => {
            let (a, b) = w.same_or_two(&cells);
            one(w.call(|| ptr_eq::same(a, b)))
        }
        "e4-ptr-format" => one(w.call(|| ptr_format::label(byte))),
        "e4-ptr-hash" => one(w.call(|| ptr_hash::bucket(byte))),
        "e4-ptr-operators" => {
            let (a, b) = w.two(&cells);
            one(w.call(|| (operators::lt(a, b), operators::ge(a, b), operators::cmp(a, b), operators::largest(a, b), operators::erased(a, b))))
        }
        "e4-ptr-order" => {
            let (a, b) = w.two(&cells);
            one(w.call(|| order::before(a, b)))
        }
        "e4-ptr-range" => {
            let (line, copy) = (b"key=value".to_vec(), b"value".to_vec());
            one(w.call(|| range::is_inside(&line, if w.other() { &copy } else { &line[4..] })))
        }
        "e4-refused-by-type" => one(w.call(|| by_type::largest_room(&[w.list([1u8])]))),
        "e4-stack-depth" => one(w.call(|| depth::depth(100))),
        "e4-unlawful-borrow" => {
            let pair = |i: u32| (unlawful_borrow::Key { at: i, kind: 7 }, i);
            let map: BTreeMap<_, _> = w.filled(12, pair);
            one(w.call(|| unlawful_borrow::of_kind(&map, 7)))
        }
        "e4-unlawful-order" => {
            let map: BTreeMap<_, _> = w.filled(12, |i| (unlawful_order::Key(i), i));
            one(w.call(|| unlawful_order::any(&map)))
        }
        "e4-order-of-a-projection" => {
            use projected_order::{Key, Wrapped};
            let map: BTreeMap<Wrapped<projected_order::Tag>, _> = w.filled(12, |i| (Wrapped(Key(i)), i));
            one(w.call(|| projected_order::any(&map)))
        }
        "e4-vec-capacity" => one(w.call(|| capacity::room(&w.list([1u8])))),
        "e4-vec-is-not-data" => {
            let (mut all, mut d) = (vec![], Draw(3));
            for _ in 0..SAMPLES {
                let n = 1 + d.below(6);
                let own = w.list((0..n).map(|_| not_data::Kinds(1 << d.below(16))).collect::<Vec<_>>());
                // One node more than there is, so that some inputs panic.
                let edges = (0..d.below(8)).map(|_| not_data::Edge { from: d.below(n + 1) as u32, to: d.below(n) as u32 });
                let edges = w.list(edges.collect::<Vec<_>>());
                all.push(w.call(|| not_data::propagate(&own, &edges)));
            }
            Some(all)
        }
        "e4-vecdeque-layout" => {
            let bytes: VecDeque<u8> = if w.other() {
                let mut ring = VecDeque::with_capacity(4);
                ring.extend([0, 0, 1, 2]);
                ring.drain(..2);
                ring.extend([3, 4]);
                ring
            } else {
                VecDeque::from(vec![1, 2, 3, 4])
            };
            one(w.call(|| ring::first_run(&bytes)))
        }
        _ => None,
    }
}

/// Uses the stack, so that what is called below lies elsewhere.
fn deeper<T>(n: u32, f: &dyn Fn() -> T) -> T {
    let room = std::hint::black_box([n; 97]);
    let result = if n == 0 { f() } else { deeper(n - 1, f) };
    std::hint::black_box(&room);
    result
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let [id, way] = &arguments[..] else { panic!("purity ID WAY") };
    let way = match way.as_str() {
        "plain" => Way::Plain,
        "layout" => Way::Layout,
        "all" => Way::All,
        _ => std::process::exit(2),
    };
    let run = || results(id, way);
    let all = if way == Way::Plain {
        run()
    } else {
        for n in 1..200 {
            std::mem::forget(vec![1u8; n * 7]);
        }
        deeper(11, &run)
    };
    match all {
        Some(all) => println!("{}", all.join("\n")),
        None => std::process::exit(3),
    }
}
