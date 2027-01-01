//! Targets: E4 (page 2)
//! Shows: the position of an element, found by identity: equal lists and equal elements, two
//!   positions.
//! Why: the same `Eq` on pointers, inside a loop an author writes when the element type has no
//!   `PartialEq`.

pub struct Item {
    pub weight: u32,
}

pub fn index_of(items: &[Item; 2], item: &Item) -> u32 {
    let mut i = 0;
    while i < 2 {
        if core::ptr::eq(&items[i], item) {
            return if i == 0 { 0 } else { 1 };
        }
        i += 1;
    }
    2
}

fn main() {
    let items = [Item { weight: 5 }, Item { weight: 5 }];
    assert_eq!(items[0].weight, items[1].weight);
    assert_ne!(index_of(&items, &items[0]), index_of(&items, &items[1]));
    println!("the item of weight 5 in the list (5, 5): at 0 and at 1");
}
