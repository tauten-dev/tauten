//! Prints the table of variant 2. `check.sh` compares it with the recorded one. (The program itself is the library,
//! run by its tests in memory: its reader and its engine do not exist.)
use sketch_cargo_tauten::tiers::*;
fn main() {
    let c = |b: bool| if b { "green" } else { "RED" };
    println!("{:<27} {:<11} {:<13} {:<16} {:<8} `find` can compile the product (page, variant)", "situation", "function", "tier a, page", "tier a, variant", "tier b");
    for (name, s) in SITUATIONS {
        for determined in [true, false] {
            let (page, variant) = (stated_by_the_page(s, determined), stated_by_the_variant(s, determined));
            // `find` needs the product compiled through the wrapper, and tier a's findings are compile errors (10:28).
            println!("{name:<27} {:<11} {:<13} {:<16} {:<8} {}, {}", if determined { "determined" } else { "witnesses" }, c(page), c(variant), c(tier_b(s, determined)), page, variant);
        }
    }
    let nested = |a: fn(Situation, bool) -> bool| SITUATIONS.iter().all(|(_, s)| [true, false].iter().all(|d| !tier_b(*s, *d) || a(*s, *d)));
    println!("theorem Q1, green at b gives green at a on the same tree and no cache: page {}, variant {}", nested(stated_by_the_page), nested(stated_by_the_variant));
}
