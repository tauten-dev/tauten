-- Two gates joined by `or` under `<=>`. With one of them deleted (true) the other can be
-- made false without effect, so only making both false shows that Admit needs a gate.
sig Key {}
sig Req { signature, owner: lone Key }
one sig Door { admits: set Req }

pred signed[r: Req] { some r.signature }
pred owned[r: Req] { some r.owner }

fact Mechanism { all r: Req | r in Door.admits <=> (signed[r] or owned[r]) }

assert Admit { all r: Req | (some r.signature and some r.owner) => r in Door.admits }

check Admit for 3 expect 0
