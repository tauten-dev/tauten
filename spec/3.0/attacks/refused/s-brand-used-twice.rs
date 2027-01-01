//! Targets: Theorem C, generative brand (page 3)
//! Shows: two vectors from one brand.
//! Why: the compiler refuses the program.

pub struct Brand;
pub struct BrandedVec(Brand);

fn main() {
    let brand = Brand;
    let _first = BrandedVec(brand);
    let _second = BrandedVec(brand);
}
