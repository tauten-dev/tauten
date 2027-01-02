"""The constructor compares hashes with the derived order."""
import sys
f = sys.argv[1]; s = open(f).read()
def sub(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a)
    s = s.replace(a, b)
sub("#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]\npub struct Hash256", "#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]\npub struct Hash256")
sub("!before(&list[i - 1], &list[i])", "list[i - 1] >= list[i]")
open(f, "w").write(s)
