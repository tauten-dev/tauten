//! Targets: Rule NV (page 4)
//! Shows: a parser whose answer is a tree. It never gives the leaf `true`, and both variants of the tree have a case.
//! Why: the answer is inside a variant. A rule that asks for every `bool` inside the type has no end here, because the
//!   type holds itself; so the list of positions needs a stated boundary.

pub enum Tree {
    Leaf(bool),
    Node(Box<Tree>, Box<Tree>),
}

/// `t` and `f` are leaves, `&` joins the two trees after it. A stub: every leaf is `false`.
pub fn parse(text: &[u8]) -> Tree {
    match text {
        [b'&', rest @ ..] => {
            let (left, right) = rest.split_at(rest.len() / 2);
            Tree::Node(Box::new(parse(left)), Box::new(parse(right)))
        }
        _ => Tree::Leaf(false),
    }
}

/// "A tree that begins with `&` is a node, and a leaf that is true was written `t`."
fn law(text: &[u8], out: &Tree) -> bool {
    match out {
        Tree::Node(..) => text.first() == Some(&b'&'),
        Tree::Leaf(value) => text.first() != Some(&b'&') && (!value || text == b"t"),
    }
}

fn holds_true(tree: &Tree) -> bool {
    match tree {
        Tree::Leaf(value) => *value,
        Tree::Node(left, right) => holds_true(left) || holds_true(right),
    }
}

fn main() {
    for text in [&b"t"[..], b"f", b"&tt", b"&tf", b"&&ttt", b""] {
        assert!(law(text, &parse(text)) && !holds_true(&parse(text)));
    }
    assert!(matches!(parse(b"&tt"), Tree::Node(..)) && matches!(parse(b"t"), Tree::Leaf(_)));
    println!("no leaf is ever true; Leaf and Node both have a case");
}
