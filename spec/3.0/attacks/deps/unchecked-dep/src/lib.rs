//! A dependency whose profile turns overflow checks off. It uses the same function of the standard
//! library as the product, at the same type.
pub fn checksum(bytes: &[u8]) -> u8 {
    bytes.iter().sum::<u8>()
}
