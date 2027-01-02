"""The constructor sorts with the library."""
import sys
f = sys.argv[1]; s = open(f).read()
def sub(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a)
    s = s.replace(a, b)
sub("#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]\npub struct Hash256", "#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]\npub struct Hash256")
sub("pub fn checked(list: Vec<Hash256>) -> Option<Hashes> { if", "pub fn checked(mut list: Vec<Hash256>) -> Option<Hashes> { list.sort_unstable(); list.dedup(); if")
open(f, "w").write(s)
