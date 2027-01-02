//! Targets: `determined` by the shape of the law (page 4, 4.4) and A2
//! Shows: a law of the form `out == e(x)` whose `==` is derived for the type of the answer.
//! Why: the opposite direction: such a law accepts one answer for each input.

#[derive(Debug, Clone, PartialEq)]
pub struct Parsed {
    pub value: u32,
    pub name: Option<String>,
}

pub fn parse(x: u32, name: &str) -> Parsed {
    Parsed { value: x / 2, name: Some(name.to_owned()) }
}

pub fn halves(x: &u32, name: &&str, out: &Parsed) -> bool {
    let expected = Parsed { value: x / 2, name: Some((*name).to_owned()) };
    *out == expected
}

fn main() {
    let others = [Parsed { value: 4, name: Some("a".into()) }, Parsed { value: 3, name: None }, Parsed { value: 3, name: Some("b".into()) }];
    if halves(&7, &"a", &parse(7, "a")) && !others.iter().any(|o| halves(&7, &"a", o)) {
        println!("not shown: the law accepts the answer and none of three others");
        std::process::exit(3);
    }
}
