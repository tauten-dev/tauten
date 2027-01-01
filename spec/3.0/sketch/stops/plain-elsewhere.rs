// B-11: page 03 line 30, used from another module.
pub mod types {
    #[tauten::plain("any number")]
    pub struct Raw(u64);
}
pub fn parse(n: u64) -> types::Raw { types::Raw(n) }
