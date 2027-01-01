// B-10: page 03's `lit::<const V>()` for a type over text: the file name `policy.txt`.
pub struct Name(&'static str);
impl Name { pub const fn lit<const V: &'static str>() -> Name { Name(V) } }
