pub fn depth<T: Copy>(n: u32, item: T) -> u32 {
    if n == 0 { 0 } else { 1 + depth(n - 1, (item, item)) }
}
