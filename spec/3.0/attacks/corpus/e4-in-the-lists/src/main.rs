//! Targets: The catalog (page 2, 2.2) and the definition of data (page 2, 2.7)
//! Shows: ordinary kernel code over lists, text, maps, options and closures is a function of its
//!   arguments, however those were built: with spare capacity, from another history, or at another
//!   place.
//! Why: every call into the standard library is `unknown` until somebody has audited it, and the
//!   collections are not data by their fields. Then no function here may be a kernel function.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Grade {
    Low,
    High(u8),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Order {
    pub id: u32,
    pub name: String,
    pub grade: Grade,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bad {
    Empty,
    Number,
}

/// Arithmetic, comparison, casts, arrays, tuples, `match`, a loop.
pub fn mix(a: u32, b: i8, flag: bool, c: char) -> (u64, bool) {
    let table = [1u32, 10, 100, 1000];
    let mut sum = u64::from(a) + (b as u8 as u64);
    for i in 0..4 {
        sum = sum * 3 % 1_000_003 + u64::from(table[i] ^ (a >> i));
    }
    let wide = match c {
        'a'..='z' => 1,
        _ if flag && a != 0 => 2,
        _ => 3,
    };
    (sum + wide, !flag || b < 0)
}

/// Text in, a list out, an error that is a value.
pub fn parse(text: &str) -> Result<Vec<Order>, Bad> {
    let mut orders = vec![];
    for line in text.lines().filter(|l| !l.is_empty()) {
        let (id, name) = line.trim().split_once(' ').ok_or(Bad::Empty)?;
        let id = id.parse::<u32>().map_err(|_| Bad::Number)?;
        let grade = if id > 9 { Grade::High((id % 256) as u8) } else { Grade::Low };
        orders.push(Order { id, name: name.to_string(), grade });
    }
    Ok(orders)
}

/// Sorting, a map, a set, closures that capture.
pub fn rank(orders: &[Order], least: Grade) -> Vec<(u32, usize)> {
    let mut of = BTreeMap::new();
    for o in orders.iter().filter(|o| o.grade >= least) {
        *of.entry(o.id).or_insert(0) += o.name.len();
    }
    let ids: BTreeSet<u32> = orders.iter().map(|o| o.id).collect();
    let mut all: Vec<(u32, usize)> = of.into_iter().filter(|(id, _)| ids.contains(id)).collect();
    all.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
    all
}

/// A `&mut` parameter: its value before is an input and its value after is an output.
pub fn take(queue: &mut VecDeque<u32>, most: usize) -> Option<u32> {
    while queue.len() > most {
        queue.pop_front();
    }
    queue.iter().copied().max()
}

/// Text made from values.
pub fn report(orders: &[Order]) -> String {
    let mut text = String::new();
    for (n, o) in orders.iter().enumerate() {
        text.push_str(&format!("{n}: {} {:?}\n", o.name, o.grade));
    }
    text
}

fn main() {
    let text = "7 bolt\n12 nut\n\n7 screw";
    let orders = parse(text).unwrap();
    let mut roomy = Vec::with_capacity(100);
    roomy.extend(orders.iter().cloned());
    assert_eq!(rank(&orders, Grade::Low), rank(&roomy, Grade::Low));
    assert_eq!(rank(&orders, Grade::Low), [(7, 9), (12, 3)]);
    assert_eq!(report(&orders), report(&roomy));
    assert_eq!(mix(1, -1, true, 'a'), mix(1, -1, true, 'a'));
    let (mut straight, mut wrapped) = (VecDeque::from([1, 9, 3]), VecDeque::with_capacity(4));
    wrapped.extend([0, 0, 1, 9]);
    wrapped.drain(..2);
    wrapped.push_back(3);
    assert_eq!(take(&mut straight, 2), take(&mut wrapped, 2));
    assert_eq!(straight, wrapped);
    println!("five functions of values, and the first rules have `unknown` for four of them");
}
