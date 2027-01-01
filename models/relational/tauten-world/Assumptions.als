/* Which assumptions each objective needs: every subset of the six (1, 2, 3 for M1 to
 * M3, D DependenceSeen, B EveryRunOnBot, H HistoryKept), for the tool as proposed with the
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
O1green__D: check { With[D3b, D5c, DependenceSeen] implies O1_Green[D2c, Wide] } for 3
O1green__B: check { With[D3b, D5c, EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__H: check { With[D3b, D5c, HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__12: check { With[D3b, D5c, M1 + M2] implies O1_Green[D2c, Wide] } for 3
O1green__13: check { With[D3b, D5c, M1 + M3] implies O1_Green[D2c, Wide] } for 3
O1green__1D: check { With[D3b, D5c, M1 + DependenceSeen] implies O1_Green[D2c, Wide] } for 3
O1green__1B: check { With[D3b, D5c, M1 + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__1H: check { With[D3b, D5c, M1 + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__23: check { With[D3b, D5c, M2 + M3] implies O1_Green[D2c, Wide] } for 3
O1green__2D: check { With[D3b, D5c, M2 + DependenceSeen] implies O1_Green[D2c, Wide] } for 3
O1green__2B: check { With[D3b, D5c, M2 + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__2H: check { With[D3b, D5c, M2 + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__3D: check { With[D3b, D5c, M3 + DependenceSeen] implies O1_Green[D2c, Wide] } for 3
O1green__3B: check { With[D3b, D5c, M3 + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__3H: check { With[D3b, D5c, M3 + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__DB: check { With[D3b, D5c, DependenceSeen + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__DH: check { With[D3b, D5c, DependenceSeen + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__BH: check { With[D3b, D5c, EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__123: check { With[D3b, D5c, M1 + M2 + M3] implies O1_Green[D2c, Wide] } for 3
O1green__12D: check { With[D3b, D5c, M1 + M2 + DependenceSeen] implies O1_Green[D2c, Wide] } for 3
O1green__12B: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__12H: check { With[D3b, D5c, M1 + M2 + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__13D: check { With[D3b, D5c, M1 + M3 + DependenceSeen] implies O1_Green[D2c, Wide] } for 3
O1green__13B: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__13H: check { With[D3b, D5c, M1 + M3 + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__1DB: check { With[D3b, D5c, M1 + DependenceSeen + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__1DH: check { With[D3b, D5c, M1 + DependenceSeen + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__1BH: check { With[D3b, D5c, M1 + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__23D: check { With[D3b, D5c, M2 + M3 + DependenceSeen] implies O1_Green[D2c, Wide] } for 3
O1green__23B: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__23H: check { With[D3b, D5c, M2 + M3 + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__2DB: check { With[D3b, D5c, M2 + DependenceSeen + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__2DH: check { With[D3b, D5c, M2 + DependenceSeen + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__2BH: check { With[D3b, D5c, M2 + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__3DB: check { With[D3b, D5c, M3 + DependenceSeen + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__3DH: check { With[D3b, D5c, M3 + DependenceSeen + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__3BH: check { With[D3b, D5c, M3 + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__DBH: check { With[D3b, D5c, DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__123D: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen] implies O1_Green[D2c, Wide] } for 3
O1green__123B: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__123H: check { With[D3b, D5c, M1 + M2 + M3 + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__12DB: check { With[D3b, D5c, M1 + M2 + DependenceSeen + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__12DH: check { With[D3b, D5c, M1 + M2 + DependenceSeen + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__12BH: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__13DB: check { With[D3b, D5c, M1 + M3 + DependenceSeen + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__13DH: check { With[D3b, D5c, M1 + M3 + DependenceSeen + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__13BH: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__1DBH: check { With[D3b, D5c, M1 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__23DB: check { With[D3b, D5c, M2 + M3 + DependenceSeen + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__23DH: check { With[D3b, D5c, M2 + M3 + DependenceSeen + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__23BH: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__2DBH: check { With[D3b, D5c, M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__3DBH: check { With[D3b, D5c, M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__123DB: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot] implies O1_Green[D2c, Wide] } for 3
O1green__123DH: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__123BH: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__12DBH: check { With[D3b, D5c, M1 + M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__13DBH: check { With[D3b, D5c, M1 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__23DBH: check { With[D3b, D5c, M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1green__123DBH: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Green[D2c, Wide] } for 3
O1strength__0: check { With[D3b, D5c, none] implies O1_Strength[Wide] } for 3
O1strength__1: check { With[D3b, D5c, M1] implies O1_Strength[Wide] } for 3
O1strength__2: check { With[D3b, D5c, M2] implies O1_Strength[Wide] } for 3
O1strength__3: check { With[D3b, D5c, M3] implies O1_Strength[Wide] } for 3
O1strength__D: check { With[D3b, D5c, DependenceSeen] implies O1_Strength[Wide] } for 3
O1strength__B: check { With[D3b, D5c, EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__H: check { With[D3b, D5c, HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__12: check { With[D3b, D5c, M1 + M2] implies O1_Strength[Wide] } for 3
O1strength__13: check { With[D3b, D5c, M1 + M3] implies O1_Strength[Wide] } for 3
O1strength__1D: check { With[D3b, D5c, M1 + DependenceSeen] implies O1_Strength[Wide] } for 3
O1strength__1B: check { With[D3b, D5c, M1 + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__1H: check { With[D3b, D5c, M1 + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__23: check { With[D3b, D5c, M2 + M3] implies O1_Strength[Wide] } for 3
O1strength__2D: check { With[D3b, D5c, M2 + DependenceSeen] implies O1_Strength[Wide] } for 3
O1strength__2B: check { With[D3b, D5c, M2 + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__2H: check { With[D3b, D5c, M2 + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__3D: check { With[D3b, D5c, M3 + DependenceSeen] implies O1_Strength[Wide] } for 3
O1strength__3B: check { With[D3b, D5c, M3 + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__3H: check { With[D3b, D5c, M3 + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__DB: check { With[D3b, D5c, DependenceSeen + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__DH: check { With[D3b, D5c, DependenceSeen + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__BH: check { With[D3b, D5c, EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__123: check { With[D3b, D5c, M1 + M2 + M3] implies O1_Strength[Wide] } for 3
O1strength__12D: check { With[D3b, D5c, M1 + M2 + DependenceSeen] implies O1_Strength[Wide] } for 3
O1strength__12B: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__12H: check { With[D3b, D5c, M1 + M2 + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__13D: check { With[D3b, D5c, M1 + M3 + DependenceSeen] implies O1_Strength[Wide] } for 3
O1strength__13B: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__13H: check { With[D3b, D5c, M1 + M3 + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__1DB: check { With[D3b, D5c, M1 + DependenceSeen + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__1DH: check { With[D3b, D5c, M1 + DependenceSeen + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__1BH: check { With[D3b, D5c, M1 + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__23D: check { With[D3b, D5c, M2 + M3 + DependenceSeen] implies O1_Strength[Wide] } for 3
O1strength__23B: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__23H: check { With[D3b, D5c, M2 + M3 + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__2DB: check { With[D3b, D5c, M2 + DependenceSeen + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__2DH: check { With[D3b, D5c, M2 + DependenceSeen + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__2BH: check { With[D3b, D5c, M2 + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__3DB: check { With[D3b, D5c, M3 + DependenceSeen + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__3DH: check { With[D3b, D5c, M3 + DependenceSeen + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__3BH: check { With[D3b, D5c, M3 + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__DBH: check { With[D3b, D5c, DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__123D: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen] implies O1_Strength[Wide] } for 3
O1strength__123B: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__123H: check { With[D3b, D5c, M1 + M2 + M3 + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__12DB: check { With[D3b, D5c, M1 + M2 + DependenceSeen + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__12DH: check { With[D3b, D5c, M1 + M2 + DependenceSeen + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__12BH: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__13DB: check { With[D3b, D5c, M1 + M3 + DependenceSeen + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__13DH: check { With[D3b, D5c, M1 + M3 + DependenceSeen + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__13BH: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__1DBH: check { With[D3b, D5c, M1 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__23DB: check { With[D3b, D5c, M2 + M3 + DependenceSeen + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__23DH: check { With[D3b, D5c, M2 + M3 + DependenceSeen + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__23BH: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__2DBH: check { With[D3b, D5c, M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__3DBH: check { With[D3b, D5c, M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__123DB: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot] implies O1_Strength[Wide] } for 3
O1strength__123DH: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__123BH: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__12DBH: check { With[D3b, D5c, M1 + M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__13DBH: check { With[D3b, D5c, M1 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__23DBH: check { With[D3b, D5c, M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1strength__123DBH: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Strength[Wide] } for 3
O1aside_D3b__0: check { With[D3b, D5c, none] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__1: check { With[D3b, D5c, M1] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__2: check { With[D3b, D5c, M2] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__3: check { With[D3b, D5c, M3] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__D: check { With[D3b, D5c, DependenceSeen] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__B: check { With[D3b, D5c, EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__H: check { With[D3b, D5c, HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__12: check { With[D3b, D5c, M1 + M2] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__13: check { With[D3b, D5c, M1 + M3] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__1D: check { With[D3b, D5c, M1 + DependenceSeen] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__1B: check { With[D3b, D5c, M1 + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__1H: check { With[D3b, D5c, M1 + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__23: check { With[D3b, D5c, M2 + M3] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__2D: check { With[D3b, D5c, M2 + DependenceSeen] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__2B: check { With[D3b, D5c, M2 + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__2H: check { With[D3b, D5c, M2 + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__3D: check { With[D3b, D5c, M3 + DependenceSeen] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__3B: check { With[D3b, D5c, M3 + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__3H: check { With[D3b, D5c, M3 + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__DB: check { With[D3b, D5c, DependenceSeen + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__DH: check { With[D3b, D5c, DependenceSeen + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__BH: check { With[D3b, D5c, EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__123: check { With[D3b, D5c, M1 + M2 + M3] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__12D: check { With[D3b, D5c, M1 + M2 + DependenceSeen] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__12B: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__12H: check { With[D3b, D5c, M1 + M2 + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__13D: check { With[D3b, D5c, M1 + M3 + DependenceSeen] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__13B: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__13H: check { With[D3b, D5c, M1 + M3 + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__1DB: check { With[D3b, D5c, M1 + DependenceSeen + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__1DH: check { With[D3b, D5c, M1 + DependenceSeen + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__1BH: check { With[D3b, D5c, M1 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__23D: check { With[D3b, D5c, M2 + M3 + DependenceSeen] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__23B: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__23H: check { With[D3b, D5c, M2 + M3 + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__2DB: check { With[D3b, D5c, M2 + DependenceSeen + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__2DH: check { With[D3b, D5c, M2 + DependenceSeen + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__2BH: check { With[D3b, D5c, M2 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__3DB: check { With[D3b, D5c, M3 + DependenceSeen + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__3DH: check { With[D3b, D5c, M3 + DependenceSeen + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__3BH: check { With[D3b, D5c, M3 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__DBH: check { With[D3b, D5c, DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__123D: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__123B: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__123H: check { With[D3b, D5c, M1 + M2 + M3 + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__12DB: check { With[D3b, D5c, M1 + M2 + DependenceSeen + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__12DH: check { With[D3b, D5c, M1 + M2 + DependenceSeen + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__12BH: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__13DB: check { With[D3b, D5c, M1 + M3 + DependenceSeen + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__13DH: check { With[D3b, D5c, M1 + M3 + DependenceSeen + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__13BH: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__1DBH: check { With[D3b, D5c, M1 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__23DB: check { With[D3b, D5c, M2 + M3 + DependenceSeen + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__23DH: check { With[D3b, D5c, M2 + M3 + DependenceSeen + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__23BH: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__2DBH: check { With[D3b, D5c, M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__3DBH: check { With[D3b, D5c, M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__123DB: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__123DH: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__123BH: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__12DBH: check { With[D3b, D5c, M1 + M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__13DBH: check { With[D3b, D5c, M1 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__23DBH: check { With[D3b, D5c, M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3b__123DBH: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Aside[D3b, Wide] } for 3
O1aside_D3c__0: check { With[D3c, D5c, none] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__1: check { With[D3c, D5c, M1] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__2: check { With[D3c, D5c, M2] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__3: check { With[D3c, D5c, M3] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__D: check { With[D3c, D5c, DependenceSeen] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__B: check { With[D3c, D5c, EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__H: check { With[D3c, D5c, HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__12: check { With[D3c, D5c, M1 + M2] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__13: check { With[D3c, D5c, M1 + M3] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__1D: check { With[D3c, D5c, M1 + DependenceSeen] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__1B: check { With[D3c, D5c, M1 + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__1H: check { With[D3c, D5c, M1 + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__23: check { With[D3c, D5c, M2 + M3] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__2D: check { With[D3c, D5c, M2 + DependenceSeen] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__2B: check { With[D3c, D5c, M2 + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__2H: check { With[D3c, D5c, M2 + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__3D: check { With[D3c, D5c, M3 + DependenceSeen] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__3B: check { With[D3c, D5c, M3 + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__3H: check { With[D3c, D5c, M3 + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__DB: check { With[D3c, D5c, DependenceSeen + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__DH: check { With[D3c, D5c, DependenceSeen + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__BH: check { With[D3c, D5c, EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__123: check { With[D3c, D5c, M1 + M2 + M3] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__12D: check { With[D3c, D5c, M1 + M2 + DependenceSeen] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__12B: check { With[D3c, D5c, M1 + M2 + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__12H: check { With[D3c, D5c, M1 + M2 + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__13D: check { With[D3c, D5c, M1 + M3 + DependenceSeen] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__13B: check { With[D3c, D5c, M1 + M3 + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__13H: check { With[D3c, D5c, M1 + M3 + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__1DB: check { With[D3c, D5c, M1 + DependenceSeen + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__1DH: check { With[D3c, D5c, M1 + DependenceSeen + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__1BH: check { With[D3c, D5c, M1 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__23D: check { With[D3c, D5c, M2 + M3 + DependenceSeen] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__23B: check { With[D3c, D5c, M2 + M3 + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__23H: check { With[D3c, D5c, M2 + M3 + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__2DB: check { With[D3c, D5c, M2 + DependenceSeen + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__2DH: check { With[D3c, D5c, M2 + DependenceSeen + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__2BH: check { With[D3c, D5c, M2 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__3DB: check { With[D3c, D5c, M3 + DependenceSeen + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__3DH: check { With[D3c, D5c, M3 + DependenceSeen + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__3BH: check { With[D3c, D5c, M3 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__DBH: check { With[D3c, D5c, DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__123D: check { With[D3c, D5c, M1 + M2 + M3 + DependenceSeen] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__123B: check { With[D3c, D5c, M1 + M2 + M3 + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__123H: check { With[D3c, D5c, M1 + M2 + M3 + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__12DB: check { With[D3c, D5c, M1 + M2 + DependenceSeen + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__12DH: check { With[D3c, D5c, M1 + M2 + DependenceSeen + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__12BH: check { With[D3c, D5c, M1 + M2 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__13DB: check { With[D3c, D5c, M1 + M3 + DependenceSeen + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__13DH: check { With[D3c, D5c, M1 + M3 + DependenceSeen + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__13BH: check { With[D3c, D5c, M1 + M3 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__1DBH: check { With[D3c, D5c, M1 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__23DB: check { With[D3c, D5c, M2 + M3 + DependenceSeen + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__23DH: check { With[D3c, D5c, M2 + M3 + DependenceSeen + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__23BH: check { With[D3c, D5c, M2 + M3 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__2DBH: check { With[D3c, D5c, M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__3DBH: check { With[D3c, D5c, M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__123DB: check { With[D3c, D5c, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__123DH: check { With[D3c, D5c, M1 + M2 + M3 + DependenceSeen + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__123BH: check { With[D3c, D5c, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__12DBH: check { With[D3c, D5c, M1 + M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__13DBH: check { With[D3c, D5c, M1 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__23DBH: check { With[D3c, D5c, M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O1aside_D3c__123DBH: check { With[D3c, D5c, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O1_Aside[D3c, Wide] } for 3
O2__0: check { With[D3b, D5c, none] implies O2[D4c, Wide] } for 3
O2__1: check { With[D3b, D5c, M1] implies O2[D4c, Wide] } for 3
O2__2: check { With[D3b, D5c, M2] implies O2[D4c, Wide] } for 3
O2__3: check { With[D3b, D5c, M3] implies O2[D4c, Wide] } for 3
O2__D: check { With[D3b, D5c, DependenceSeen] implies O2[D4c, Wide] } for 3
O2__B: check { With[D3b, D5c, EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__H: check { With[D3b, D5c, HistoryKept] implies O2[D4c, Wide] } for 3
O2__12: check { With[D3b, D5c, M1 + M2] implies O2[D4c, Wide] } for 3
O2__13: check { With[D3b, D5c, M1 + M3] implies O2[D4c, Wide] } for 3
O2__1D: check { With[D3b, D5c, M1 + DependenceSeen] implies O2[D4c, Wide] } for 3
O2__1B: check { With[D3b, D5c, M1 + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__1H: check { With[D3b, D5c, M1 + HistoryKept] implies O2[D4c, Wide] } for 3
O2__23: check { With[D3b, D5c, M2 + M3] implies O2[D4c, Wide] } for 3
O2__2D: check { With[D3b, D5c, M2 + DependenceSeen] implies O2[D4c, Wide] } for 3
O2__2B: check { With[D3b, D5c, M2 + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__2H: check { With[D3b, D5c, M2 + HistoryKept] implies O2[D4c, Wide] } for 3
O2__3D: check { With[D3b, D5c, M3 + DependenceSeen] implies O2[D4c, Wide] } for 3
O2__3B: check { With[D3b, D5c, M3 + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__3H: check { With[D3b, D5c, M3 + HistoryKept] implies O2[D4c, Wide] } for 3
O2__DB: check { With[D3b, D5c, DependenceSeen + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__DH: check { With[D3b, D5c, DependenceSeen + HistoryKept] implies O2[D4c, Wide] } for 3
O2__BH: check { With[D3b, D5c, EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__123: check { With[D3b, D5c, M1 + M2 + M3] implies O2[D4c, Wide] } for 3
O2__12D: check { With[D3b, D5c, M1 + M2 + DependenceSeen] implies O2[D4c, Wide] } for 3
O2__12B: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__12H: check { With[D3b, D5c, M1 + M2 + HistoryKept] implies O2[D4c, Wide] } for 3
O2__13D: check { With[D3b, D5c, M1 + M3 + DependenceSeen] implies O2[D4c, Wide] } for 3
O2__13B: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__13H: check { With[D3b, D5c, M1 + M3 + HistoryKept] implies O2[D4c, Wide] } for 3
O2__1DB: check { With[D3b, D5c, M1 + DependenceSeen + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__1DH: check { With[D3b, D5c, M1 + DependenceSeen + HistoryKept] implies O2[D4c, Wide] } for 3
O2__1BH: check { With[D3b, D5c, M1 + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__23D: check { With[D3b, D5c, M2 + M3 + DependenceSeen] implies O2[D4c, Wide] } for 3
O2__23B: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__23H: check { With[D3b, D5c, M2 + M3 + HistoryKept] implies O2[D4c, Wide] } for 3
O2__2DB: check { With[D3b, D5c, M2 + DependenceSeen + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__2DH: check { With[D3b, D5c, M2 + DependenceSeen + HistoryKept] implies O2[D4c, Wide] } for 3
O2__2BH: check { With[D3b, D5c, M2 + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__3DB: check { With[D3b, D5c, M3 + DependenceSeen + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__3DH: check { With[D3b, D5c, M3 + DependenceSeen + HistoryKept] implies O2[D4c, Wide] } for 3
O2__3BH: check { With[D3b, D5c, M3 + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__DBH: check { With[D3b, D5c, DependenceSeen + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__123D: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen] implies O2[D4c, Wide] } for 3
O2__123B: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__123H: check { With[D3b, D5c, M1 + M2 + M3 + HistoryKept] implies O2[D4c, Wide] } for 3
O2__12DB: check { With[D3b, D5c, M1 + M2 + DependenceSeen + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__12DH: check { With[D3b, D5c, M1 + M2 + DependenceSeen + HistoryKept] implies O2[D4c, Wide] } for 3
O2__12BH: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__13DB: check { With[D3b, D5c, M1 + M3 + DependenceSeen + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__13DH: check { With[D3b, D5c, M1 + M3 + DependenceSeen + HistoryKept] implies O2[D4c, Wide] } for 3
O2__13BH: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__1DBH: check { With[D3b, D5c, M1 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__23DB: check { With[D3b, D5c, M2 + M3 + DependenceSeen + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__23DH: check { With[D3b, D5c, M2 + M3 + DependenceSeen + HistoryKept] implies O2[D4c, Wide] } for 3
O2__23BH: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__2DBH: check { With[D3b, D5c, M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__3DBH: check { With[D3b, D5c, M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__123DB: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot] implies O2[D4c, Wide] } for 3
O2__123DH: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + HistoryKept] implies O2[D4c, Wide] } for 3
O2__123BH: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__12DBH: check { With[D3b, D5c, M1 + M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__13DBH: check { With[D3b, D5c, M1 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__23DBH: check { With[D3b, D5c, M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O2__123DBH: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O2[D4c, Wide] } for 3
O3run_D5a__0: check { With[D3b, D5a, none] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__1: check { With[D3b, D5a, M1] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__2: check { With[D3b, D5a, M2] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__3: check { With[D3b, D5a, M3] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__D: check { With[D3b, D5a, DependenceSeen] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__B: check { With[D3b, D5a, EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__H: check { With[D3b, D5a, HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__12: check { With[D3b, D5a, M1 + M2] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__13: check { With[D3b, D5a, M1 + M3] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__1D: check { With[D3b, D5a, M1 + DependenceSeen] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__1B: check { With[D3b, D5a, M1 + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__1H: check { With[D3b, D5a, M1 + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__23: check { With[D3b, D5a, M2 + M3] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__2D: check { With[D3b, D5a, M2 + DependenceSeen] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__2B: check { With[D3b, D5a, M2 + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__2H: check { With[D3b, D5a, M2 + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__3D: check { With[D3b, D5a, M3 + DependenceSeen] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__3B: check { With[D3b, D5a, M3 + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__3H: check { With[D3b, D5a, M3 + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__DB: check { With[D3b, D5a, DependenceSeen + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__DH: check { With[D3b, D5a, DependenceSeen + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__BH: check { With[D3b, D5a, EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__123: check { With[D3b, D5a, M1 + M2 + M3] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__12D: check { With[D3b, D5a, M1 + M2 + DependenceSeen] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__12B: check { With[D3b, D5a, M1 + M2 + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__12H: check { With[D3b, D5a, M1 + M2 + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__13D: check { With[D3b, D5a, M1 + M3 + DependenceSeen] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__13B: check { With[D3b, D5a, M1 + M3 + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__13H: check { With[D3b, D5a, M1 + M3 + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__1DB: check { With[D3b, D5a, M1 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__1DH: check { With[D3b, D5a, M1 + DependenceSeen + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__1BH: check { With[D3b, D5a, M1 + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__23D: check { With[D3b, D5a, M2 + M3 + DependenceSeen] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__23B: check { With[D3b, D5a, M2 + M3 + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__23H: check { With[D3b, D5a, M2 + M3 + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__2DB: check { With[D3b, D5a, M2 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__2DH: check { With[D3b, D5a, M2 + DependenceSeen + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__2BH: check { With[D3b, D5a, M2 + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__3DB: check { With[D3b, D5a, M3 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__3DH: check { With[D3b, D5a, M3 + DependenceSeen + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__3BH: check { With[D3b, D5a, M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__DBH: check { With[D3b, D5a, DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__123D: check { With[D3b, D5a, M1 + M2 + M3 + DependenceSeen] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__123B: check { With[D3b, D5a, M1 + M2 + M3 + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__123H: check { With[D3b, D5a, M1 + M2 + M3 + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__12DB: check { With[D3b, D5a, M1 + M2 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__12DH: check { With[D3b, D5a, M1 + M2 + DependenceSeen + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__12BH: check { With[D3b, D5a, M1 + M2 + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__13DB: check { With[D3b, D5a, M1 + M3 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__13DH: check { With[D3b, D5a, M1 + M3 + DependenceSeen + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__13BH: check { With[D3b, D5a, M1 + M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__1DBH: check { With[D3b, D5a, M1 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__23DB: check { With[D3b, D5a, M2 + M3 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__23DH: check { With[D3b, D5a, M2 + M3 + DependenceSeen + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__23BH: check { With[D3b, D5a, M2 + M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__2DBH: check { With[D3b, D5a, M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__3DBH: check { With[D3b, D5a, M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__123DB: check { With[D3b, D5a, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__123DH: check { With[D3b, D5a, M1 + M2 + M3 + DependenceSeen + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__123BH: check { With[D3b, D5a, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__12DBH: check { With[D3b, D5a, M1 + M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__13DBH: check { With[D3b, D5a, M1 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__23DBH: check { With[D3b, D5a, M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5a__123DBH: check { With[D3b, D5a, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5a, D6c, WithStatement] } for 3
O3run_D5b__0: check { With[D3b, D5b, none] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__1: check { With[D3b, D5b, M1] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__2: check { With[D3b, D5b, M2] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__3: check { With[D3b, D5b, M3] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__D: check { With[D3b, D5b, DependenceSeen] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__B: check { With[D3b, D5b, EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__H: check { With[D3b, D5b, HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__12: check { With[D3b, D5b, M1 + M2] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__13: check { With[D3b, D5b, M1 + M3] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__1D: check { With[D3b, D5b, M1 + DependenceSeen] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__1B: check { With[D3b, D5b, M1 + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__1H: check { With[D3b, D5b, M1 + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__23: check { With[D3b, D5b, M2 + M3] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__2D: check { With[D3b, D5b, M2 + DependenceSeen] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__2B: check { With[D3b, D5b, M2 + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__2H: check { With[D3b, D5b, M2 + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__3D: check { With[D3b, D5b, M3 + DependenceSeen] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__3B: check { With[D3b, D5b, M3 + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__3H: check { With[D3b, D5b, M3 + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__DB: check { With[D3b, D5b, DependenceSeen + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__DH: check { With[D3b, D5b, DependenceSeen + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__BH: check { With[D3b, D5b, EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__123: check { With[D3b, D5b, M1 + M2 + M3] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__12D: check { With[D3b, D5b, M1 + M2 + DependenceSeen] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__12B: check { With[D3b, D5b, M1 + M2 + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__12H: check { With[D3b, D5b, M1 + M2 + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__13D: check { With[D3b, D5b, M1 + M3 + DependenceSeen] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__13B: check { With[D3b, D5b, M1 + M3 + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__13H: check { With[D3b, D5b, M1 + M3 + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__1DB: check { With[D3b, D5b, M1 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__1DH: check { With[D3b, D5b, M1 + DependenceSeen + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__1BH: check { With[D3b, D5b, M1 + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__23D: check { With[D3b, D5b, M2 + M3 + DependenceSeen] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__23B: check { With[D3b, D5b, M2 + M3 + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__23H: check { With[D3b, D5b, M2 + M3 + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__2DB: check { With[D3b, D5b, M2 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__2DH: check { With[D3b, D5b, M2 + DependenceSeen + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__2BH: check { With[D3b, D5b, M2 + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__3DB: check { With[D3b, D5b, M3 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__3DH: check { With[D3b, D5b, M3 + DependenceSeen + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__3BH: check { With[D3b, D5b, M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__DBH: check { With[D3b, D5b, DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__123D: check { With[D3b, D5b, M1 + M2 + M3 + DependenceSeen] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__123B: check { With[D3b, D5b, M1 + M2 + M3 + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__123H: check { With[D3b, D5b, M1 + M2 + M3 + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__12DB: check { With[D3b, D5b, M1 + M2 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__12DH: check { With[D3b, D5b, M1 + M2 + DependenceSeen + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__12BH: check { With[D3b, D5b, M1 + M2 + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__13DB: check { With[D3b, D5b, M1 + M3 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__13DH: check { With[D3b, D5b, M1 + M3 + DependenceSeen + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__13BH: check { With[D3b, D5b, M1 + M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__1DBH: check { With[D3b, D5b, M1 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__23DB: check { With[D3b, D5b, M2 + M3 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__23DH: check { With[D3b, D5b, M2 + M3 + DependenceSeen + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__23BH: check { With[D3b, D5b, M2 + M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__2DBH: check { With[D3b, D5b, M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__3DBH: check { With[D3b, D5b, M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__123DB: check { With[D3b, D5b, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__123DH: check { With[D3b, D5b, M1 + M2 + M3 + DependenceSeen + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__123BH: check { With[D3b, D5b, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__12DBH: check { With[D3b, D5b, M1 + M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__13DBH: check { With[D3b, D5b, M1 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__23DBH: check { With[D3b, D5b, M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5b__123DBH: check { With[D3b, D5b, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5b, D6c, WithStatement] } for 3
O3run_D5c__0: check { With[D3b, D5c, none] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__1: check { With[D3b, D5c, M1] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__2: check { With[D3b, D5c, M2] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__3: check { With[D3b, D5c, M3] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__D: check { With[D3b, D5c, DependenceSeen] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__B: check { With[D3b, D5c, EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__H: check { With[D3b, D5c, HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__12: check { With[D3b, D5c, M1 + M2] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__13: check { With[D3b, D5c, M1 + M3] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__1D: check { With[D3b, D5c, M1 + DependenceSeen] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__1B: check { With[D3b, D5c, M1 + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__1H: check { With[D3b, D5c, M1 + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__23: check { With[D3b, D5c, M2 + M3] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__2D: check { With[D3b, D5c, M2 + DependenceSeen] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__2B: check { With[D3b, D5c, M2 + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__2H: check { With[D3b, D5c, M2 + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__3D: check { With[D3b, D5c, M3 + DependenceSeen] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__3B: check { With[D3b, D5c, M3 + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__3H: check { With[D3b, D5c, M3 + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__DB: check { With[D3b, D5c, DependenceSeen + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__DH: check { With[D3b, D5c, DependenceSeen + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__BH: check { With[D3b, D5c, EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__123: check { With[D3b, D5c, M1 + M2 + M3] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__12D: check { With[D3b, D5c, M1 + M2 + DependenceSeen] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__12B: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__12H: check { With[D3b, D5c, M1 + M2 + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__13D: check { With[D3b, D5c, M1 + M3 + DependenceSeen] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__13B: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__13H: check { With[D3b, D5c, M1 + M3 + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__1DB: check { With[D3b, D5c, M1 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__1DH: check { With[D3b, D5c, M1 + DependenceSeen + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__1BH: check { With[D3b, D5c, M1 + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__23D: check { With[D3b, D5c, M2 + M3 + DependenceSeen] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__23B: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__23H: check { With[D3b, D5c, M2 + M3 + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__2DB: check { With[D3b, D5c, M2 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__2DH: check { With[D3b, D5c, M2 + DependenceSeen + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__2BH: check { With[D3b, D5c, M2 + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__3DB: check { With[D3b, D5c, M3 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__3DH: check { With[D3b, D5c, M3 + DependenceSeen + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__3BH: check { With[D3b, D5c, M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__DBH: check { With[D3b, D5c, DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__123D: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__123B: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__123H: check { With[D3b, D5c, M1 + M2 + M3 + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__12DB: check { With[D3b, D5c, M1 + M2 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__12DH: check { With[D3b, D5c, M1 + M2 + DependenceSeen + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__12BH: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__13DB: check { With[D3b, D5c, M1 + M3 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__13DH: check { With[D3b, D5c, M1 + M3 + DependenceSeen + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__13BH: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__1DBH: check { With[D3b, D5c, M1 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__23DB: check { With[D3b, D5c, M2 + M3 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__23DH: check { With[D3b, D5c, M2 + M3 + DependenceSeen + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__23BH: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__2DBH: check { With[D3b, D5c, M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__3DBH: check { With[D3b, D5c, M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__123DB: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__123DH: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__123BH: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__12DBH: check { With[D3b, D5c, M1 + M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__13DBH: check { With[D3b, D5c, M1 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__23DBH: check { With[D3b, D5c, M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c__123DBH: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Run[D5c, D6c, WithStatement] } for 3
O3run_D5c_release_half__0: check { With[D3b, D5c, none] implies SinceRelease_Run } for 3
O3run_D5c_release_half__1: check { With[D3b, D5c, M1] implies SinceRelease_Run } for 3
O3run_D5c_release_half__2: check { With[D3b, D5c, M2] implies SinceRelease_Run } for 3
O3run_D5c_release_half__3: check { With[D3b, D5c, M3] implies SinceRelease_Run } for 3
O3run_D5c_release_half__D: check { With[D3b, D5c, DependenceSeen] implies SinceRelease_Run } for 3
O3run_D5c_release_half__B: check { With[D3b, D5c, EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__H: check { With[D3b, D5c, HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__12: check { With[D3b, D5c, M1 + M2] implies SinceRelease_Run } for 3
O3run_D5c_release_half__13: check { With[D3b, D5c, M1 + M3] implies SinceRelease_Run } for 3
O3run_D5c_release_half__1D: check { With[D3b, D5c, M1 + DependenceSeen] implies SinceRelease_Run } for 3
O3run_D5c_release_half__1B: check { With[D3b, D5c, M1 + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__1H: check { With[D3b, D5c, M1 + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__23: check { With[D3b, D5c, M2 + M3] implies SinceRelease_Run } for 3
O3run_D5c_release_half__2D: check { With[D3b, D5c, M2 + DependenceSeen] implies SinceRelease_Run } for 3
O3run_D5c_release_half__2B: check { With[D3b, D5c, M2 + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__2H: check { With[D3b, D5c, M2 + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__3D: check { With[D3b, D5c, M3 + DependenceSeen] implies SinceRelease_Run } for 3
O3run_D5c_release_half__3B: check { With[D3b, D5c, M3 + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__3H: check { With[D3b, D5c, M3 + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__DB: check { With[D3b, D5c, DependenceSeen + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__DH: check { With[D3b, D5c, DependenceSeen + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__BH: check { With[D3b, D5c, EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__123: check { With[D3b, D5c, M1 + M2 + M3] implies SinceRelease_Run } for 3
O3run_D5c_release_half__12D: check { With[D3b, D5c, M1 + M2 + DependenceSeen] implies SinceRelease_Run } for 3
O3run_D5c_release_half__12B: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__12H: check { With[D3b, D5c, M1 + M2 + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__13D: check { With[D3b, D5c, M1 + M3 + DependenceSeen] implies SinceRelease_Run } for 3
O3run_D5c_release_half__13B: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__13H: check { With[D3b, D5c, M1 + M3 + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__1DB: check { With[D3b, D5c, M1 + DependenceSeen + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__1DH: check { With[D3b, D5c, M1 + DependenceSeen + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__1BH: check { With[D3b, D5c, M1 + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__23D: check { With[D3b, D5c, M2 + M3 + DependenceSeen] implies SinceRelease_Run } for 3
O3run_D5c_release_half__23B: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__23H: check { With[D3b, D5c, M2 + M3 + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__2DB: check { With[D3b, D5c, M2 + DependenceSeen + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__2DH: check { With[D3b, D5c, M2 + DependenceSeen + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__2BH: check { With[D3b, D5c, M2 + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__3DB: check { With[D3b, D5c, M3 + DependenceSeen + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__3DH: check { With[D3b, D5c, M3 + DependenceSeen + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__3BH: check { With[D3b, D5c, M3 + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__DBH: check { With[D3b, D5c, DependenceSeen + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__123D: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen] implies SinceRelease_Run } for 3
O3run_D5c_release_half__123B: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__123H: check { With[D3b, D5c, M1 + M2 + M3 + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__12DB: check { With[D3b, D5c, M1 + M2 + DependenceSeen + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__12DH: check { With[D3b, D5c, M1 + M2 + DependenceSeen + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__12BH: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__13DB: check { With[D3b, D5c, M1 + M3 + DependenceSeen + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__13DH: check { With[D3b, D5c, M1 + M3 + DependenceSeen + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__13BH: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__1DBH: check { With[D3b, D5c, M1 + DependenceSeen + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__23DB: check { With[D3b, D5c, M2 + M3 + DependenceSeen + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__23DH: check { With[D3b, D5c, M2 + M3 + DependenceSeen + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__23BH: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__2DBH: check { With[D3b, D5c, M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__3DBH: check { With[D3b, D5c, M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__123DB: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot] implies SinceRelease_Run } for 3
O3run_D5c_release_half__123DH: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__123BH: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__12DBH: check { With[D3b, D5c, M1 + M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__13DBH: check { With[D3b, D5c, M1 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__23DBH: check { With[D3b, D5c, M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3run_D5c_release_half__123DBH: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies SinceRelease_Run } for 3
O3release_D5c_release_half__0: check { With[D3b, D5c, none] implies SinceRelease_Release } for 3
O3release_D5c_release_half__1: check { With[D3b, D5c, M1] implies SinceRelease_Release } for 3
O3release_D5c_release_half__2: check { With[D3b, D5c, M2] implies SinceRelease_Release } for 3
O3release_D5c_release_half__3: check { With[D3b, D5c, M3] implies SinceRelease_Release } for 3
O3release_D5c_release_half__D: check { With[D3b, D5c, DependenceSeen] implies SinceRelease_Release } for 3
O3release_D5c_release_half__B: check { With[D3b, D5c, EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__H: check { With[D3b, D5c, HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__12: check { With[D3b, D5c, M1 + M2] implies SinceRelease_Release } for 3
O3release_D5c_release_half__13: check { With[D3b, D5c, M1 + M3] implies SinceRelease_Release } for 3
O3release_D5c_release_half__1D: check { With[D3b, D5c, M1 + DependenceSeen] implies SinceRelease_Release } for 3
O3release_D5c_release_half__1B: check { With[D3b, D5c, M1 + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__1H: check { With[D3b, D5c, M1 + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__23: check { With[D3b, D5c, M2 + M3] implies SinceRelease_Release } for 3
O3release_D5c_release_half__2D: check { With[D3b, D5c, M2 + DependenceSeen] implies SinceRelease_Release } for 3
O3release_D5c_release_half__2B: check { With[D3b, D5c, M2 + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__2H: check { With[D3b, D5c, M2 + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__3D: check { With[D3b, D5c, M3 + DependenceSeen] implies SinceRelease_Release } for 3
O3release_D5c_release_half__3B: check { With[D3b, D5c, M3 + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__3H: check { With[D3b, D5c, M3 + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__DB: check { With[D3b, D5c, DependenceSeen + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__DH: check { With[D3b, D5c, DependenceSeen + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__BH: check { With[D3b, D5c, EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__123: check { With[D3b, D5c, M1 + M2 + M3] implies SinceRelease_Release } for 3
O3release_D5c_release_half__12D: check { With[D3b, D5c, M1 + M2 + DependenceSeen] implies SinceRelease_Release } for 3
O3release_D5c_release_half__12B: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__12H: check { With[D3b, D5c, M1 + M2 + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__13D: check { With[D3b, D5c, M1 + M3 + DependenceSeen] implies SinceRelease_Release } for 3
O3release_D5c_release_half__13B: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__13H: check { With[D3b, D5c, M1 + M3 + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__1DB: check { With[D3b, D5c, M1 + DependenceSeen + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__1DH: check { With[D3b, D5c, M1 + DependenceSeen + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__1BH: check { With[D3b, D5c, M1 + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__23D: check { With[D3b, D5c, M2 + M3 + DependenceSeen] implies SinceRelease_Release } for 3
O3release_D5c_release_half__23B: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__23H: check { With[D3b, D5c, M2 + M3 + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__2DB: check { With[D3b, D5c, M2 + DependenceSeen + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__2DH: check { With[D3b, D5c, M2 + DependenceSeen + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__2BH: check { With[D3b, D5c, M2 + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__3DB: check { With[D3b, D5c, M3 + DependenceSeen + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__3DH: check { With[D3b, D5c, M3 + DependenceSeen + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__3BH: check { With[D3b, D5c, M3 + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__DBH: check { With[D3b, D5c, DependenceSeen + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__123D: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen] implies SinceRelease_Release } for 3
O3release_D5c_release_half__123B: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__123H: check { With[D3b, D5c, M1 + M2 + M3 + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__12DB: check { With[D3b, D5c, M1 + M2 + DependenceSeen + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__12DH: check { With[D3b, D5c, M1 + M2 + DependenceSeen + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__12BH: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__13DB: check { With[D3b, D5c, M1 + M3 + DependenceSeen + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__13DH: check { With[D3b, D5c, M1 + M3 + DependenceSeen + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__13BH: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__1DBH: check { With[D3b, D5c, M1 + DependenceSeen + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__23DB: check { With[D3b, D5c, M2 + M3 + DependenceSeen + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__23DH: check { With[D3b, D5c, M2 + M3 + DependenceSeen + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__23BH: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__2DBH: check { With[D3b, D5c, M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__3DBH: check { With[D3b, D5c, M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__123DB: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot] implies SinceRelease_Release } for 3
O3release_D5c_release_half__123DH: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__123BH: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__12DBH: check { With[D3b, D5c, M1 + M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__13DBH: check { With[D3b, D5c, M1 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__23DBH: check { With[D3b, D5c, M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c_release_half__123DBH: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies SinceRelease_Release } for 3
O3release_D5c__0: check { With[D3b, D5c, none] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__1: check { With[D3b, D5c, M1] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__2: check { With[D3b, D5c, M2] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__3: check { With[D3b, D5c, M3] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__D: check { With[D3b, D5c, DependenceSeen] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__B: check { With[D3b, D5c, EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__H: check { With[D3b, D5c, HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__12: check { With[D3b, D5c, M1 + M2] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__13: check { With[D3b, D5c, M1 + M3] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__1D: check { With[D3b, D5c, M1 + DependenceSeen] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__1B: check { With[D3b, D5c, M1 + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__1H: check { With[D3b, D5c, M1 + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__23: check { With[D3b, D5c, M2 + M3] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__2D: check { With[D3b, D5c, M2 + DependenceSeen] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__2B: check { With[D3b, D5c, M2 + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__2H: check { With[D3b, D5c, M2 + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__3D: check { With[D3b, D5c, M3 + DependenceSeen] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__3B: check { With[D3b, D5c, M3 + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__3H: check { With[D3b, D5c, M3 + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__DB: check { With[D3b, D5c, DependenceSeen + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__DH: check { With[D3b, D5c, DependenceSeen + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__BH: check { With[D3b, D5c, EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__123: check { With[D3b, D5c, M1 + M2 + M3] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__12D: check { With[D3b, D5c, M1 + M2 + DependenceSeen] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__12B: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__12H: check { With[D3b, D5c, M1 + M2 + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__13D: check { With[D3b, D5c, M1 + M3 + DependenceSeen] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__13B: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__13H: check { With[D3b, D5c, M1 + M3 + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__1DB: check { With[D3b, D5c, M1 + DependenceSeen + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__1DH: check { With[D3b, D5c, M1 + DependenceSeen + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__1BH: check { With[D3b, D5c, M1 + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__23D: check { With[D3b, D5c, M2 + M3 + DependenceSeen] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__23B: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__23H: check { With[D3b, D5c, M2 + M3 + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__2DB: check { With[D3b, D5c, M2 + DependenceSeen + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__2DH: check { With[D3b, D5c, M2 + DependenceSeen + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__2BH: check { With[D3b, D5c, M2 + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__3DB: check { With[D3b, D5c, M3 + DependenceSeen + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__3DH: check { With[D3b, D5c, M3 + DependenceSeen + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__3BH: check { With[D3b, D5c, M3 + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__DBH: check { With[D3b, D5c, DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__123D: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__123B: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__123H: check { With[D3b, D5c, M1 + M2 + M3 + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__12DB: check { With[D3b, D5c, M1 + M2 + DependenceSeen + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__12DH: check { With[D3b, D5c, M1 + M2 + DependenceSeen + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__12BH: check { With[D3b, D5c, M1 + M2 + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__13DB: check { With[D3b, D5c, M1 + M3 + DependenceSeen + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__13DH: check { With[D3b, D5c, M1 + M3 + DependenceSeen + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__13BH: check { With[D3b, D5c, M1 + M3 + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__1DBH: check { With[D3b, D5c, M1 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__23DB: check { With[D3b, D5c, M2 + M3 + DependenceSeen + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__23DH: check { With[D3b, D5c, M2 + M3 + DependenceSeen + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__23BH: check { With[D3b, D5c, M2 + M3 + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__2DBH: check { With[D3b, D5c, M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__3DBH: check { With[D3b, D5c, M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__123DB: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__123DH: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__123BH: check { With[D3b, D5c, M1 + M2 + M3 + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__12DBH: check { With[D3b, D5c, M1 + M2 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__13DBH: check { With[D3b, D5c, M1 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__23DBH: check { With[D3b, D5c, M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3
O3release_D5c__123DBH: check { With[D3b, D5c, M1 + M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept] implies O3_Release[D5c, D6c, WithStatement] } for 3

// O1 and O2 in the narrow reading.
pred WithN[s: set Assumption] { AllProposed and Recommended[Narrow, WithStatement] and Assume.on = s }
N_O1green__0: check { WithN[none] implies O1_Green[D2c, Narrow] } for 3
N_O1green__1: check { WithN[M1] implies O1_Green[D2c, Narrow] } for 3
N_O1green__2: check { WithN[M2] implies O1_Green[D2c, Narrow] } for 3
N_O1green__12: check { WithN[M1 + M2] implies O1_Green[D2c, Narrow] } for 3
N_O1strength__0: check { WithN[none] implies O1_Strength[Narrow] } for 3
N_O1strength__1: check { WithN[M1] implies O1_Strength[Narrow] } for 3
N_O1strength__2: check { WithN[M2] implies O1_Strength[Narrow] } for 3
N_O1strength__12: check { WithN[M1 + M2] implies O1_Strength[Narrow] } for 3
N_O1aside_D3b__0: check { WithN[none] implies O1_Aside[D3b, Narrow] } for 3
N_O1aside_D3b__1: check { WithN[M1] implies O1_Aside[D3b, Narrow] } for 3
N_O1aside_D3b__2: check { WithN[M2] implies O1_Aside[D3b, Narrow] } for 3
N_O1aside_D3b__12: check { WithN[M1 + M2] implies O1_Aside[D3b, Narrow] } for 3
N_O2__0: check { WithN[none] implies O2[D4c, Narrow] } for 3
N_O2__1: check { WithN[M1] implies O2[D4c, Narrow] } for 3
N_O2__2: check { WithN[M2] implies O2[D4c, Narrow] } for 3
N_O2__12: check { WithN[M1 + M2] implies O2[D4c, Narrow] } for 3
