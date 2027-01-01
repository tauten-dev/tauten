-- The gates can go while Direct#1 is there, and then Direct#1 can go too, because the two
-- deleted gates agree. In that final core each gate matters again and must be put back.
sig Key {}
sig Req { signature, owner: lone Key, vip: lone Key }
one sig Door { admits: set Req }

pred signed[r: Req] { some r.signature }
pred owned[r: Req] { some r.owner }

fact Direct {
  all r: Req | some r.vip => r in Door.admits
  all r: Req | r in Door.admits <=> (signed[r] <=> owned[r])
}

assert Admit { all r: Req | some r.vip => r in Door.admits }

check Admit for 3 expect 0
