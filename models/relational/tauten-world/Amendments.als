/* Changes of wording that the other files suggest, tried in the same way. Proposals, not decisions.
 *   G: a listed function may be green without a checked statement if the result names it, and a run
 *      that checked no kernel function may be green if the result names every function it left out.
 *   P: D6 also counts the pin of tauten, and the comparison is made by the tool of the base.
 */
module Amendments
open Faults

pred O1_Green_G[w: Reading] { all r: Green {
  r.on.lock = r.on.shape
  known[r.on] in r.on.fns
  all f: known[r.on] | f in r.aside or some s: established[r] |
    f in r.on.claims[s] and some r.says[s] & strong and (w = Wide implies f in r.on.dep[s])
  known[r.on] & r.on.decides in r.on.accepts + r.aside
} }
pred O3_P { O3[D5c, D6c, WithStatement]
  all r: Run, x: base[D5c, r.on] | KPin <: loosened[x, r.on] in r.counted }
pred Amended { O1_Green_G[Wide] and O1_Strength[Wide] and O1_Aside[D3b, Wide]
  and O2[D4c, Wide] and O3_P }
pred NoKernelG { some r: Green | no known[r.on] and some r.on.fns }
pred OneWorldFnG { some r: Green, f: known[r.on] | some (r.on.claims).f and
  all s: (r.on.claims).f | some r.on.restsOn[s] & kind.WorldText }

G_NoKernel: run { Assume.on = Assumption and Amended and NoKernelG } for 3
G_OneWorldFn: run { Assume.on = Assumption and Amended and OneWorldFnG } for 3
G_ZeroClaims: check { Amended implies no r: Run | S_ZeroClaims[r] } for 3
G_NoDependence: check { Amended implies no r: Run | S_NoDependence[r] } for 3
G_Refuses: check { Amended implies no r: Run | S_Refuses[r] } for 3
G_Lock: check { Amended implies no r: Run | S_Lock[r] } for 3
G_Drift: check { Amended implies no r: Run | S_Drift[r] } for 3
G_CutProduct: check { Amended implies no r: Run | S_CutProduct[r] } for 3
G_CutTauten: check { Amended implies no r: Run | S_CutTauten[r] } for 3
G_Marker: check { Amended implies no r: Run | S_Marker[r] } for 3
G_Pin: check { Amended implies no r: Run | S_Pin[r] } for 3
G_Fix: check { Amended implies no r: Run | S_Fix[r] } for 3
G_Spread: check { Amended implies no r: Run | S_Spread[r] } for 3
