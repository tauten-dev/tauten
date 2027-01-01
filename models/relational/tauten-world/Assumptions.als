/* Which assumptions each objective needs: every subset of the five, for the tool as proposed with the
 * recommended options (D3 c and D5 a, b beside them). A name ends in the assumptions that are on.
 * Written out by a script from one line per row; every command is an ordinary Alloy command.
 */
module Assumptions
open TautenWorld

pred With[b: D3, e: D5, s: set Assumption] {
  Version.mode = Proposed
  Built.d2 = D2c and Built.d3 = b and Built.d4 = D4c and Built.d5 = e and Built.d6 = D6c
  Built.rd = Wide and Built.kl = WithStatement
  Assume.on = s
}
/* D5 (c) has two halves. These state the half "since the last release" alone. */
pred SinceRelease_Run { all r: Run, x: lastRelease[r.on].commit |
  kinds[D6c, WithStatement] <: loosened[x, r.on] in r.counted }
pred SinceRelease_Release { all e: Release, x: lastRelease[e.commit].commit |
  kinds[D6c, WithStatement] <: loosened[x, e.commit] in e.lists }

O1green__0: check { With[D3b, D5c, none] implies O1_Green[D2c, Wide] } for 3
O1green__1: check { With[D3b, D5c, M1] implies O1_Green[D2c, Wide] } for 3
O1green__2: check { With[D3b, D5c, M2] implies O1_Green[D2c, Wide] } for 3
O1green__3: check { With[D3b, D5c, M3] implies O1_Green[D2c, Wide] } for 3
O1green__B: check { With[D3b, D5c, EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__H: check { With[D3b, D5c, HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__12: check { With[D3b, D5c, M1 + M2] implies O1_Green[D2c, Wide] } for 3
O1green__13: check { With[D3b, D5c, M1 + M3] implies O1_Green[D2c, Wide] } for 3
O1green__1B: check { With[D3b, D5c, M1 + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__1H: check { With[D3b, D5c, M1 + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__23: check { With[D3b, D5c, M2 + M3] implies O1_Green[D2c, Wide] } for 3
O1green__2B: check { With[D3b, D5c, M2 + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__2H: check { With[D3b, D5c, M2 + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__3B: check { With[D3b, D5c, M3 + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__3H: check { With[D3b, D5c, M3 + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__BH: check { With[D3b, D5c, EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__123: check { With[D3b, D5c, M1 + M2 + M3] implies O1_Green[D2c, Wide] } for 3
O1green__12B: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__12H: check { With[D3b, D5c, M1 + M2 + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__13B: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__13H: check { With[D3b, D5c, M1 + M3 + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__1BH: check { With[D3b, D5c, M1 + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__23B: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__23H: check { With[D3b, D5c, M2 + M3 + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__2BH: check { With[D3b, D5c, M2 + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__3BH: check { With[D3b, D5c, M3 + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__123B: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__123H: check { With[D3b, D5c, M1 + M2 + M3 + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__12BH: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__13BH: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__23BH: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__123BH: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1strength__0: check { With[D3b, D5c, none] implies O1_Strength[Wide] } for 3
O1strength__1: check { With[D3b, D5c, M1] implies O1_Strength[Wide] } for 3
O1strength__2: check { With[D3b, D5c, M2] implies O1_Strength[Wide] } for 3
O1strength__3: check { With[D3b, D5c, M3] implies O1_Strength[Wide] } for 3
O1strength__B: check { With[D3b, D5c, EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__H: check { With[D3b, D5c, HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__12: check { With[D3b, D5c, M1 + M2] implies O1_Strength[Wide] } for 3
O1strength__13: check { With[D3b, D5c, M1 + M3] implies O1_Strength[Wide] } for 3
O1strength__1B: check { With[D3b, D5c, M1 + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__1H: check { With[D3b, D5c, M1 + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__23: check { With[D3b, D5c, M2 + M3] implies O1_Strength[Wide] } for 3
O1strength__2B: check { With[D3b, D5c, M2 + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__2H: check { With[D3b, D5c, M2 + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__3B: check { With[D3b, D5c, M3 + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__3H: check { With[D3b, D5c, M3 + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__BH: check { With[D3b, D5c, EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__123: check { With[D3b, D5c, M1 + M2 + M3] implies O1_Strength[Wide] } for 3
O1strength__12B: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__12H: check { With[D3b, D5c, M1 + M2 + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__13B: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__13H: check { With[D3b, D5c, M1 + M3 + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__1BH: check { With[D3b, D5c, M1 + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__23B: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__23H: check { With[D3b, D5c, M2 + M3 + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__2BH: check { With[D3b, D5c, M2 + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__3BH: check { With[D3b, D5c, M3 + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__123B: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__123H: check { With[D3b, D5c, M1 + M2 + M3 + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__12BH: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__13BH: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__23BH: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__123BH: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1aside_D3b__0: check { With[D3b, D5c, none] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__1: check { With[D3b, D5c, M1] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__2: check { With[D3b, D5c, M2] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__3: check { With[D3b, D5c, M3] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__B: check { With[D3b, D5c, EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__H: check { With[D3b, D5c, HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__12: check { With[D3b, D5c, M1 + M2] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__13: check { With[D3b, D5c, M1 + M3] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__1B: check { With[D3b, D5c, M1 + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__1H: check { With[D3b, D5c, M1 + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__23: check { With[D3b, D5c, M2 + M3] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__2B: check { With[D3b, D5c, M2 + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__2H: check { With[D3b, D5c, M2 + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__3B: check { With[D3b, D5c, M3 + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__3H: check { With[D3b, D5c, M3 + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__BH: check { With[D3b, D5c, EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__123: check { With[D3b, D5c, M1 + M2 + M3] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__12B: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__12H: check { With[D3b, D5c, M1 + M2 + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__13B: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__13H: check { With[D3b, D5c, M1 + M3 + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__1BH: check { With[D3b, D5c, M1 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__23B: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__23H: check { With[D3b, D5c, M2 + M3 + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__2BH: check { With[D3b, D5c, M2 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__3BH: check { With[D3b, D5c, M3 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__123B: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__123H: check { With[D3b, D5c, M1 + M2 + M3 + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__12BH: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__13BH: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__23BH: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__123BH: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3c__0: check { With[D3c, D5c, none] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__1: check { With[D3c, D5c, M1] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__2: check { With[D3c, D5c, M2] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__3: check { With[D3c, D5c, M3] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__B: check { With[D3c, D5c, EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__H: check { With[D3c, D5c, HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__12: check { With[D3c, D5c, M1 + M2] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__13: check { With[D3c, D5c, M1 + M3] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__1B: check { With[D3c, D5c, M1 + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__1H: check { With[D3c, D5c, M1 + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__23: check { With[D3c, D5c, M2 + M3] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__2B: check { With[D3c, D5c, M2 + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__2H: check { With[D3c, D5c, M2 + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__3B: check { With[D3c, D5c, M3 + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__3H: check { With[D3c, D5c, M3 + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__BH: check { With[D3c, D5c, EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__123: check { With[D3c, D5c, M1 + M2 + M3] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__12B: check { With[D3c, D5c, M1 + M2 + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__12H: check { With[D3c, D5c, M1 + M2 + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__13B: check { With[D3c, D5c, M1 + M3 + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__13H: check { With[D3c, D5c, M1 + M3 + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__1BH: check { With[D3c, D5c, M1 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__23B: check { With[D3c, D5c, M2 + M3 + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__23H: check { With[D3c, D5c, M2 + M3 + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__2BH: check { With[D3c, D5c, M2 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__3BH: check { With[D3c, D5c, M3 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__123B: check { With[D3c, D5c, M1 + M2 + M3 + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__123H: check { With[D3c, D5c, M1 + M2 + M3 + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__12BH: check { With[D3c, D5c, M1 + M2 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__13BH: check { With[D3c, D5c, M1 + M3 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__23BH: check { With[D3c, D5c, M2 + M3 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__123BH: check { With[D3c, D5c, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O2__0: check { With[D3b, D5c, none] implies O2[D4c, Wide] } for 3
O2__1: check { With[D3b, D5c, M1] implies O2[D4c, Wide] } for 3
O2__2: check { With[D3b, D5c, M2] implies O2[D4c, Wide] } for 3
O2__3: check { With[D3b, D5c, M3] implies O2[D4c, Wide] } for 3
O2__B: check { With[D3b, D5c, EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__H: check { With[D3b, D5c, HistoryKept] implies O2[D4c, Wide] } for 3
O2__12: check { With[D3b, D5c, M1 + M2] implies O2[D4c, Wide] } for 3
O2__13: check { With[D3b, D5c, M1 + M3] implies O2[D4c, Wide] } for 3
O2__1B: check { With[D3b, D5c, M1 + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__1H: check { With[D3b, D5c, M1 + HistoryKept] implies O2[D4c, Wide] } for 3
O2__23: check { With[D3b, D5c, M2 + M3] implies O2[D4c, Wide] } for 3
O2__2B: check { With[D3b, D5c, M2 + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__2H: check { With[D3b, D5c, M2 + HistoryKept] implies O2[D4c, Wide] } for 3
O2__3B: check { With[D3b, D5c, M3 + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__3H: check { With[D3b, D5c, M3 + HistoryKept] implies O2[D4c, Wide] } for 3
O2__BH: check { With[D3b, D5c, EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__123: check { With[D3b, D5c, M1 + M2 + M3] implies O2[D4c, Wide] } for 3
O2__12B: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__12H: check { With[D3b, D5c, M1 + M2 + HistoryKept] implies O2[D4c, Wide] } for 3
O2__13B: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__13H: check { With[D3b, D5c, M1 + M3 + HistoryKept] implies O2[D4c, Wide] } for 3
O2__1BH: check { With[D3b, D5c, M1 + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__23B: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__23H: check { With[D3b, D5c, M2 + M3 + HistoryKept] implies O2[D4c, Wide] } for 3
O2__2BH: check { With[D3b, D5c, M2 + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__3BH: check { With[D3b, D5c, M3 + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__123B: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__123H: check { With[D3b, D5c, M1 + M2 + M3 + HistoryKept] implies O2[D4c, Wide] } for 3
O2__12BH: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__13BH: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__23BH: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__123BH: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O3run_D5a__0: check { With[D3b, D5a, none] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__1: check { With[D3b, D5a, M1] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__2: check { With[D3b, D5a, M2] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__3: check { With[D3b, D5a, M3] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__B: check { With[D3b, D5a, EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__H: check { With[D3b, D5a, HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__12: check { With[D3b, D5a, M1 + M2] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__13: check { With[D3b, D5a, M1 + M3] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__1B: check { With[D3b, D5a, M1 + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__1H: check { With[D3b, D5a, M1 + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__23: check { With[D3b, D5a, M2 + M3] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__2B: check { With[D3b, D5a, M2 + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__2H: check { With[D3b, D5a, M2 + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__3B: check { With[D3b, D5a, M3 + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__3H: check { With[D3b, D5a, M3 + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__BH: check { With[D3b, D5a, EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__123: check { With[D3b, D5a, M1 + M2 + M3] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__12B: check { With[D3b, D5a, M1 + M2 + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__12H: check { With[D3b, D5a, M1 + M2 + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__13B: check { With[D3b, D5a, M1 + M3 + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__13H: check { With[D3b, D5a, M1 + M3 + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__1BH: check { With[D3b, D5a, M1 + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__23B: check { With[D3b, D5a, M2 + M3 + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__23H: check { With[D3b, D5a, M2 + M3 + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__2BH: check { With[D3b, D5a, M2 + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__3BH: check { With[D3b, D5a, M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__123B: check { With[D3b, D5a, M1 + M2 + M3 + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__123H: check { With[D3b, D5a, M1 + M2 + M3 + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__12BH: check { With[D3b, D5a, M1 + M2 + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__13BH: check { With[D3b, D5a, M1 + M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__23BH: check { With[D3b, D5a, M2 + M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__123BH: check { With[D3b, D5a, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5b__0: check { With[D3b, D5b, none] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__1: check { With[D3b, D5b, M1] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__2: check { With[D3b, D5b, M2] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__3: check { With[D3b, D5b, M3] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__B: check { With[D3b, D5b, EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__H: check { With[D3b, D5b, HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__12: check { With[D3b, D5b, M1 + M2] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__13: check { With[D3b, D5b, M1 + M3] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__1B: check { With[D3b, D5b, M1 + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__1H: check { With[D3b, D5b, M1 + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__23: check { With[D3b, D5b, M2 + M3] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__2B: check { With[D3b, D5b, M2 + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__2H: check { With[D3b, D5b, M2 + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__3B: check { With[D3b, D5b, M3 + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__3H: check { With[D3b, D5b, M3 + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__BH: check { With[D3b, D5b, EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__123: check { With[D3b, D5b, M1 + M2 + M3] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__12B: check { With[D3b, D5b, M1 + M2 + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__12H: check { With[D3b, D5b, M1 + M2 + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__13B: check { With[D3b, D5b, M1 + M3 + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__13H: check { With[D3b, D5b, M1 + M3 + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__1BH: check { With[D3b, D5b, M1 + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__23B: check { With[D3b, D5b, M2 + M3 + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__23H: check { With[D3b, D5b, M2 + M3 + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__2BH: check { With[D3b, D5b, M2 + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__3BH: check { With[D3b, D5b, M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__123B: check { With[D3b, D5b, M1 + M2 + M3 + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__123H: check { With[D3b, D5b, M1 + M2 + M3 + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__12BH: check { With[D3b, D5b, M1 + M2 + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__13BH: check { With[D3b, D5b, M1 + M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__23BH: check { With[D3b, D5b, M2 + M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__123BH: check { With[D3b, D5b, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5c__0: check { With[D3b, D5c, none] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__1: check { With[D3b, D5c, M1] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__2: check { With[D3b, D5c, M2] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__3: check { With[D3b, D5c, M3] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__B: check { With[D3b, D5c, EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__H: check { With[D3b, D5c, HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__12: check { With[D3b, D5c, M1 + M2] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__13: check { With[D3b, D5c, M1 + M3] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__1B: check { With[D3b, D5c, M1 + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__1H: check { With[D3b, D5c, M1 + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__23: check { With[D3b, D5c, M2 + M3] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__2B: check { With[D3b, D5c, M2 + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__2H: check { With[D3b, D5c, M2 + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__3B: check { With[D3b, D5c, M3 + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__3H: check { With[D3b, D5c, M3 + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__BH: check { With[D3b, D5c, EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__123: check { With[D3b, D5c, M1 + M2 + M3] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__12B: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__12H: check { With[D3b, D5c, M1 + M2 + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__13B: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__13H: check { With[D3b, D5c, M1 + M3 + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__1BH: check { With[D3b, D5c, M1 + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__23B: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__23H: check { With[D3b, D5c, M2 + M3 + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__2BH: check { With[D3b, D5c, M2 + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__3BH: check { With[D3b, D5c, M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__123B: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__123H: check { With[D3b, D5c, M1 + M2 + M3 + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__12BH: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__13BH: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__23BH: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__123BH: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c_release_half__0: check { With[D3b, D5c, none] implies SinceRelease_Run } for 3
O3run_D5c_release_half__1: check { With[D3b, D5c, M1] implies SinceRelease_Run } for 3
O3run_D5c_release_half__2: check { With[D3b, D5c, M2] implies SinceRelease_Run } for 3
O3run_D5c_release_half__3: check { With[D3b, D5c, M3] implies SinceRelease_Run } for 3
O3run_D5c_release_half__B: check { With[D3b, D5c, EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__H: check { With[D3b, D5c, HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__12: check { With[D3b, D5c, M1 + M2] implies SinceRelease_Run } for 3
O3run_D5c_release_half__13: check { With[D3b, D5c, M1 + M3] implies SinceRelease_Run } for 3
O3run_D5c_release_half__1B: check { With[D3b, D5c, M1 + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__1H: check { With[D3b, D5c, M1 + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__23: check { With[D3b, D5c, M2 + M3] implies SinceRelease_Run } for 3
O3run_D5c_release_half__2B: check { With[D3b, D5c, M2 + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__2H: check { With[D3b, D5c, M2 + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__3B: check { With[D3b, D5c, M3 + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__3H: check { With[D3b, D5c, M3 + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__BH: check { With[D3b, D5c, EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__123: check { With[D3b, D5c, M1 + M2 + M3] implies SinceRelease_Run } for 3
O3run_D5c_release_half__12B: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__12H: check { With[D3b, D5c, M1 + M2 + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__13B: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__13H: check { With[D3b, D5c, M1 + M3 + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__1BH: check { With[D3b, D5c, M1 + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__23B: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__23H: check { With[D3b, D5c, M2 + M3 + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__2BH: check { With[D3b, D5c, M2 + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__3BH: check { With[D3b, D5c, M3 + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__123B: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__123H: check { With[D3b, D5c, M1 + M2 + M3 + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__12BH: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__13BH: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__23BH: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__123BH: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3release_D5c_release_half__0: check { With[D3b, D5c, none] implies SinceRelease_Release } for 3
O3release_D5c_release_half__1: check { With[D3b, D5c, M1] implies SinceRelease_Release } for 3
O3release_D5c_release_half__2: check { With[D3b, D5c, M2] implies SinceRelease_Release } for 3
O3release_D5c_release_half__3: check { With[D3b, D5c, M3] implies SinceRelease_Release } for 3
O3release_D5c_release_half__B: check { With[D3b, D5c, EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__H: check { With[D3b, D5c, HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__12: check { With[D3b, D5c, M1 + M2] implies SinceRelease_Release } for 3
O3release_D5c_release_half__13: check { With[D3b, D5c, M1 + M3] implies SinceRelease_Release } for 3
O3release_D5c_release_half__1B: check { With[D3b, D5c, M1 + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__1H: check { With[D3b, D5c, M1 + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__23: check { With[D3b, D5c, M2 + M3] implies SinceRelease_Release } for 3
O3release_D5c_release_half__2B: check { With[D3b, D5c, M2 + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__2H: check { With[D3b, D5c, M2 + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__3B: check { With[D3b, D5c, M3 + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__3H: check { With[D3b, D5c, M3 + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__BH: check { With[D3b, D5c, EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__123: check { With[D3b, D5c, M1 + M2 + M3] implies SinceRelease_Release } for 3
O3release_D5c_release_half__12B: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__12H: check { With[D3b, D5c, M1 + M2 + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__13B: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__13H: check { With[D3b, D5c, M1 + M3 + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__1BH: check { With[D3b, D5c, M1 + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__23B: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__23H: check { With[D3b, D5c, M2 + M3 + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__2BH: check { With[D3b, D5c, M2 + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__3BH: check { With[D3b, D5c, M3 + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__123B: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__123H: check { With[D3b, D5c, M1 + M2 + M3 + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__12BH: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__13BH: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__23BH: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__123BH: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c__0: check { With[D3b, D5c, none] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__1: check { With[D3b, D5c, M1] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__2: check { With[D3b, D5c, M2] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__3: check { With[D3b, D5c, M3] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__B: check { With[D3b, D5c, EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__H: check { With[D3b, D5c, HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__12: check { With[D3b, D5c, M1 + M2] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__13: check { With[D3b, D5c, M1 + M3] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__1B: check { With[D3b, D5c, M1 + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__1H: check { With[D3b, D5c, M1 + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__23: check { With[D3b, D5c, M2 + M3] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__2B: check { With[D3b, D5c, M2 + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__2H: check { With[D3b, D5c, M2 + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__3B: check { With[D3b, D5c, M3 + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__3H: check { With[D3b, D5c, M3 + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__BH: check { With[D3b, D5c, EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__123: check { With[D3b, D5c, M1 + M2 + M3] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__12B: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__12H: check { With[D3b, D5c, M1 + M2 + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__13B: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__13H: check { With[D3b, D5c, M1 + M3 + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__1BH: check { With[D3b, D5c, M1 + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__23B: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__23H: check { With[D3b, D5c, M2 + M3 + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__2BH: check { With[D3b, D5c, M2 + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__3BH: check { With[D3b, D5c, M3 + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__123B: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__123H: check { With[D3b, D5c, M1 + M2 + M3 + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__12BH: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__13BH: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__23BH: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__123BH: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
