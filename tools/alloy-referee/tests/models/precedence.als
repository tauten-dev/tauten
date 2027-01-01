-- What Alloy does with the operators the splitter reasons about. Each pair states the same
-- formula without brackets against two bracketings: the first is Alloy's reading (no
-- counterexample), the second is not (a counterexample).
var sig S {}
var sig A, B, C in S {}

SeqAnd: check { (some A ; some B and some C) iff (some A ; (some B and some C)) } for 1 but 4 steps expect 0
SeqAndNot: check { (some A ; some B and some C) iff ((some A ; some B) and some C) } for 1 but 4 steps expect 1
OrSeq: check { (some A or some B ; some C) iff ((some A or some B) ; some C) } for 1 but 4 steps expect 0
OrSeqNot: check { (some A or some B ; some C) iff (some A or (some B ; some C)) } for 1 but 4 steps expect 1
ImpliesSeq: check { (some A => some B ; some C) iff ((some A => some B) ; some C) } for 1 but 4 steps expect 0
ImpliesSeqNot: check { (some A => some B ; some C) iff (some A => (some B ; some C)) } for 1 but 4 steps expect 1
AlwaysSeq: check { (always some A ; some B) iff ((always some A) ; some B) } for 1 but 4 steps expect 0
AlwaysSeqNot: check { (always some A ; some B) iff (always (some A ; some B)) } for 1 but 4 steps expect 1
AllSeq: check { (all x: S | x in A ; some B) iff ((all x: S | x in A) ; some B) } for 1 but 4 steps expect 0
AllSeqNot: check { (all x: S | x in A ; some B) iff (all x: S | (x in A ; some B)) } for 1 but 4 steps expect 1
SeqSeq: check { (some A ; some B ; some C) iff (some A ; (some B ; some C)) } for 1 but 4 steps expect 0
SeqSeqNot: check { (some A ; some B ; some C) iff ((some A ; some B) ; some C) } for 1 but 4 steps expect 1
AlwaysImplies: check { (always some A => some B) iff ((always some A) => some B) } for 1 but 4 steps expect 0
AlwaysImpliesNot: check { (always some A => some B) iff (always (some A => some B)) } for 1 but 4 steps expect 1
OrImplies: check { (some A or some B => some C) iff (some A or (some B => some C)) } for 1 but 4 steps expect 0
OrImpliesNot: check { (some A or some B => some C) iff ((some A or some B) => some C) } for 1 but 4 steps expect 1
OrIff: check { (some A or some B <=> some C) iff (some A or (some B <=> some C)) } for 1 but 4 steps expect 0
OrIffNot: check { (some A or some B <=> some C) iff ((some A or some B) <=> some C) } for 1 but 4 steps expect 1
