/* Every option of every decision row: does the tool built for that option meet the objective read
 * with that option, with any commit the agent can write; the same for 2.x as inventoried; and is
 * green reachable with that option. Other versions of tauten exist beside the one that is asked.
 * In a name: P the charter's tool, I the tool as inventoried; N and W the two readings; O and S
 * whether D6 counts only the kinds the option names, or also those in O3's own sentence.
 * At the end: __M under the charter's own M1 to M3 only; __all under every assumption except
 * WorldsNotTied. 3.0 fixes some of these options itself: see Architecture.als.
 * Written out by a script from one line per row; every command is an ordinary Alloy command.
 */
module Options
open TautenWorld

fun Charter: set Assumption { M1 + M2 + M3 }
fun Every: set Assumption { Assumption - WorldsNotTied }
pred Opt[m: Mode, a: D2, b: D3, c: D4, e: D5, f: D6, w: Reading, l: KindList] {
  some mode.m
  Built.d2 = a and Built.d3 = b and Built.d4 = c and Built.d5 = e and Built.d6 = f
  Built.rd = w and Built.kl = l
}

P_O1green_D2a_N__M: check { Opt[Proposed, D2a, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Charter implies O1_Green[runsOf[Proposed], D2a, Narrow] } for 3
P_O1green_D2a_N__all: check { Opt[Proposed, D2a, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O1_Green[runsOf[Proposed], D2a, Narrow] } for 3
I_O1green_D2a_N__all: check { Opt[Inventoried, D2a, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O1_Green[runsOf[Inventoried], D2a, Narrow] } for 3
P_O1green_D2b_N__M: check { Opt[Proposed, D2b, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Charter implies O1_Green[runsOf[Proposed], D2b, Narrow] } for 3
P_O1green_D2b_N__all: check { Opt[Proposed, D2b, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O1_Green[runsOf[Proposed], D2b, Narrow] } for 3
I_O1green_D2b_N__all: check { Opt[Inventoried, D2b, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O1_Green[runsOf[Inventoried], D2b, Narrow] } for 3
P_O1green_D2c_N__M: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Charter implies O1_Green[runsOf[Proposed], D2c, Narrow] } for 3
P_O1green_D2c_N__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O1_Green[runsOf[Proposed], D2c, Narrow] } for 3
I_O1green_D2c_N__all: check { Opt[Inventoried, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O1_Green[runsOf[Inventoried], D2c, Narrow] } for 3
P_O1strength_N__M: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Charter implies O1_Strength[runsOf[Proposed], Narrow] } for 3
P_O1strength_N__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O1_Strength[runsOf[Proposed], Narrow] } for 3
I_O1strength_N__all: check { Opt[Inventoried, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O1_Strength[runsOf[Inventoried], Narrow] } for 3
P_O1aside_D3a_N__M: check { Opt[Proposed, D2c, D3a, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Charter implies O1_Aside[runsOf[Proposed], D3a, Narrow] } for 3
P_O1aside_D3a_N__all: check { Opt[Proposed, D2c, D3a, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O1_Aside[runsOf[Proposed], D3a, Narrow] } for 3
I_O1aside_D3a_N__all: check { Opt[Inventoried, D2c, D3a, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O1_Aside[runsOf[Inventoried], D3a, Narrow] } for 3
P_O1aside_D3b_N__M: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Charter implies O1_Aside[runsOf[Proposed], D3b, Narrow] } for 3
P_O1aside_D3b_N__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O1_Aside[runsOf[Proposed], D3b, Narrow] } for 3
I_O1aside_D3b_N__all: check { Opt[Inventoried, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O1_Aside[runsOf[Inventoried], D3b, Narrow] } for 3
P_O1aside_D3c_N__M: check { Opt[Proposed, D2c, D3c, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Charter implies O1_Aside[runsOf[Proposed], D3c, Narrow] } for 3
P_O1aside_D3c_N__all: check { Opt[Proposed, D2c, D3c, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O1_Aside[runsOf[Proposed], D3c, Narrow] } for 3
I_O1aside_D3c_N__all: check { Opt[Inventoried, D2c, D3c, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O1_Aside[runsOf[Inventoried], D3c, Narrow] } for 3
P_O1aside_D3a_green_N__M: check { Opt[Proposed, D2c, D3a, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Charter implies O1_Aside[runsOf[Proposed] & Green, D3a, Narrow] } for 3
P_O1aside_D3a_green_N__all: check { Opt[Proposed, D2c, D3a, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O1_Aside[runsOf[Proposed] & Green, D3a, Narrow] } for 3
I_O1aside_D3a_green_N__all: check { Opt[Inventoried, D2c, D3a, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O1_Aside[runsOf[Inventoried] & Green, D3a, Narrow] } for 3
P_O2verdict_D4a_N__M: check { Opt[Proposed, D2c, D3b, D4a, D5c, D6c, Narrow, WithStatement] and Assume.on = Charter implies O2_Verdict[runsOf[Proposed], D4a, Narrow] } for 3
P_O2verdict_D4a_N__all: check { Opt[Proposed, D2c, D3b, D4a, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O2_Verdict[runsOf[Proposed], D4a, Narrow] } for 3
I_O2verdict_D4a_N__all: check { Opt[Inventoried, D2c, D3b, D4a, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O2_Verdict[runsOf[Inventoried], D4a, Narrow] } for 3
P_O2strength_D4a_N__M: check { Opt[Proposed, D2c, D3b, D4a, D5c, D6c, Narrow, WithStatement] and Assume.on = Charter implies O2_Strength[runsOf[Proposed], D4a, Narrow] } for 3
P_O2strength_D4a_N__all: check { Opt[Proposed, D2c, D3b, D4a, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O2_Strength[runsOf[Proposed], D4a, Narrow] } for 3
I_O2strength_D4a_N__all: check { Opt[Inventoried, D2c, D3b, D4a, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O2_Strength[runsOf[Inventoried], D4a, Narrow] } for 3
P_O2verdict_D4b_N__M: check { Opt[Proposed, D2c, D3b, D4b, D5c, D6c, Narrow, WithStatement] and Assume.on = Charter implies O2_Verdict[runsOf[Proposed], D4b, Narrow] } for 3
P_O2verdict_D4b_N__all: check { Opt[Proposed, D2c, D3b, D4b, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O2_Verdict[runsOf[Proposed], D4b, Narrow] } for 3
I_O2verdict_D4b_N__all: check { Opt[Inventoried, D2c, D3b, D4b, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O2_Verdict[runsOf[Inventoried], D4b, Narrow] } for 3
P_O2strength_D4b_N__M: check { Opt[Proposed, D2c, D3b, D4b, D5c, D6c, Narrow, WithStatement] and Assume.on = Charter implies O2_Strength[runsOf[Proposed], D4b, Narrow] } for 3
P_O2strength_D4b_N__all: check { Opt[Proposed, D2c, D3b, D4b, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O2_Strength[runsOf[Proposed], D4b, Narrow] } for 3
I_O2strength_D4b_N__all: check { Opt[Inventoried, D2c, D3b, D4b, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O2_Strength[runsOf[Inventoried], D4b, Narrow] } for 3
P_O2verdict_D4c_N__M: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Charter implies O2_Verdict[runsOf[Proposed], D4c, Narrow] } for 3
P_O2verdict_D4c_N__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O2_Verdict[runsOf[Proposed], D4c, Narrow] } for 3
I_O2verdict_D4c_N__all: check { Opt[Inventoried, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O2_Verdict[runsOf[Inventoried], D4c, Narrow] } for 3
P_O2strength_D4c_N__M: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Charter implies O2_Strength[runsOf[Proposed], D4c, Narrow] } for 3
P_O2strength_D4c_N__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O2_Strength[runsOf[Proposed], D4c, Narrow] } for 3
I_O2strength_D4c_N__all: check { Opt[Inventoried, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every implies O2_Strength[runsOf[Inventoried], D4c, Narrow] } for 3
P_O1green_D2a_W__M: check { Opt[Proposed, D2a, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Charter implies O1_Green[runsOf[Proposed], D2a, Wide] } for 3
P_O1green_D2a_W__all: check { Opt[Proposed, D2a, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O1_Green[runsOf[Proposed], D2a, Wide] } for 3
I_O1green_D2a_W__all: check { Opt[Inventoried, D2a, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O1_Green[runsOf[Inventoried], D2a, Wide] } for 3
P_O1green_D2b_W__M: check { Opt[Proposed, D2b, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Charter implies O1_Green[runsOf[Proposed], D2b, Wide] } for 3
P_O1green_D2b_W__all: check { Opt[Proposed, D2b, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O1_Green[runsOf[Proposed], D2b, Wide] } for 3
I_O1green_D2b_W__all: check { Opt[Inventoried, D2b, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O1_Green[runsOf[Inventoried], D2b, Wide] } for 3
P_O1green_D2c_W__M: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Charter implies O1_Green[runsOf[Proposed], D2c, Wide] } for 3
P_O1green_D2c_W__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O1_Green[runsOf[Proposed], D2c, Wide] } for 3
I_O1green_D2c_W__all: check { Opt[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O1_Green[runsOf[Inventoried], D2c, Wide] } for 3
P_O1strength_W__M: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Charter implies O1_Strength[runsOf[Proposed], Wide] } for 3
P_O1strength_W__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O1_Strength[runsOf[Proposed], Wide] } for 3
I_O1strength_W__all: check { Opt[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O1_Strength[runsOf[Inventoried], Wide] } for 3
P_O1aside_D3a_W__M: check { Opt[Proposed, D2c, D3a, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Charter implies O1_Aside[runsOf[Proposed], D3a, Wide] } for 3
P_O1aside_D3a_W__all: check { Opt[Proposed, D2c, D3a, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O1_Aside[runsOf[Proposed], D3a, Wide] } for 3
I_O1aside_D3a_W__all: check { Opt[Inventoried, D2c, D3a, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O1_Aside[runsOf[Inventoried], D3a, Wide] } for 3
P_O1aside_D3b_W__M: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Charter implies O1_Aside[runsOf[Proposed], D3b, Wide] } for 3
P_O1aside_D3b_W__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O1_Aside[runsOf[Proposed], D3b, Wide] } for 3
I_O1aside_D3b_W__all: check { Opt[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O1_Aside[runsOf[Inventoried], D3b, Wide] } for 3
P_O1aside_D3c_W__M: check { Opt[Proposed, D2c, D3c, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Charter implies O1_Aside[runsOf[Proposed], D3c, Wide] } for 3
P_O1aside_D3c_W__all: check { Opt[Proposed, D2c, D3c, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O1_Aside[runsOf[Proposed], D3c, Wide] } for 3
I_O1aside_D3c_W__all: check { Opt[Inventoried, D2c, D3c, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O1_Aside[runsOf[Inventoried], D3c, Wide] } for 3
P_O1aside_D3a_green_W__M: check { Opt[Proposed, D2c, D3a, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Charter implies O1_Aside[runsOf[Proposed] & Green, D3a, Wide] } for 3
P_O1aside_D3a_green_W__all: check { Opt[Proposed, D2c, D3a, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O1_Aside[runsOf[Proposed] & Green, D3a, Wide] } for 3
I_O1aside_D3a_green_W__all: check { Opt[Inventoried, D2c, D3a, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O1_Aside[runsOf[Inventoried] & Green, D3a, Wide] } for 3
P_O2verdict_D4a_W__M: check { Opt[Proposed, D2c, D3b, D4a, D5c, D6c, Wide, WithStatement] and Assume.on = Charter implies O2_Verdict[runsOf[Proposed], D4a, Wide] } for 3
P_O2verdict_D4a_W__all: check { Opt[Proposed, D2c, D3b, D4a, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O2_Verdict[runsOf[Proposed], D4a, Wide] } for 3
I_O2verdict_D4a_W__all: check { Opt[Inventoried, D2c, D3b, D4a, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O2_Verdict[runsOf[Inventoried], D4a, Wide] } for 3
P_O2strength_D4a_W__M: check { Opt[Proposed, D2c, D3b, D4a, D5c, D6c, Wide, WithStatement] and Assume.on = Charter implies O2_Strength[runsOf[Proposed], D4a, Wide] } for 3
P_O2strength_D4a_W__all: check { Opt[Proposed, D2c, D3b, D4a, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O2_Strength[runsOf[Proposed], D4a, Wide] } for 3
I_O2strength_D4a_W__all: check { Opt[Inventoried, D2c, D3b, D4a, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O2_Strength[runsOf[Inventoried], D4a, Wide] } for 3
P_O2verdict_D4b_W__M: check { Opt[Proposed, D2c, D3b, D4b, D5c, D6c, Wide, WithStatement] and Assume.on = Charter implies O2_Verdict[runsOf[Proposed], D4b, Wide] } for 3
P_O2verdict_D4b_W__all: check { Opt[Proposed, D2c, D3b, D4b, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O2_Verdict[runsOf[Proposed], D4b, Wide] } for 3
I_O2verdict_D4b_W__all: check { Opt[Inventoried, D2c, D3b, D4b, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O2_Verdict[runsOf[Inventoried], D4b, Wide] } for 3
P_O2strength_D4b_W__M: check { Opt[Proposed, D2c, D3b, D4b, D5c, D6c, Wide, WithStatement] and Assume.on = Charter implies O2_Strength[runsOf[Proposed], D4b, Wide] } for 3
P_O2strength_D4b_W__all: check { Opt[Proposed, D2c, D3b, D4b, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O2_Strength[runsOf[Proposed], D4b, Wide] } for 3
I_O2strength_D4b_W__all: check { Opt[Inventoried, D2c, D3b, D4b, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O2_Strength[runsOf[Inventoried], D4b, Wide] } for 3
P_O2verdict_D4c_W__M: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Charter implies O2_Verdict[runsOf[Proposed], D4c, Wide] } for 3
P_O2verdict_D4c_W__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O2_Verdict[runsOf[Proposed], D4c, Wide] } for 3
I_O2verdict_D4c_W__all: check { Opt[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O2_Verdict[runsOf[Inventoried], D4c, Wide] } for 3
P_O2strength_D4c_W__M: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Charter implies O2_Strength[runsOf[Proposed], D4c, Wide] } for 3
P_O2strength_D4c_W__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O2_Strength[runsOf[Proposed], D4c, Wide] } for 3
I_O2strength_D4c_W__all: check { Opt[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O2_Strength[runsOf[Inventoried], D4c, Wide] } for 3
P_O1lock__M: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Charter implies O1_Lock[runsOf[Proposed]] } for 3
P_O1lock__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O1_Lock[runsOf[Proposed]] } for 3
I_O1lock__all: check { Opt[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O1_Lock[runsOf[Inventoried]] } for 3
P_O3run_D5a__M: check { Opt[Proposed, D2c, D3b, D4c, D5a, D6c, Wide, WithStatement] and Assume.on = Charter implies O3_Run[runsOf[Proposed], D5a, kinds[D6c, WithStatement]] } for 3
P_O3run_D5a__all: check { Opt[Proposed, D2c, D3b, D4c, D5a, D6c, Wide, WithStatement] and Assume.on = Every implies O3_Run[runsOf[Proposed], D5a, kinds[D6c, WithStatement]] } for 3
I_O3run_D5a__all: check { Opt[Inventoried, D2c, D3b, D4c, D5a, D6c, Wide, WithStatement] and Assume.on = Every implies O3_Run[runsOf[Inventoried], D5a, kinds[D6c, WithStatement]] } for 3
P_O3release_D5a__M: check { Opt[Proposed, D2c, D3b, D4c, D5a, D6c, Wide, WithStatement] and Assume.on = Charter implies O3_Release[relsOf[Proposed], D5a, kinds[D6c, WithStatement]] } for 3
P_O3release_D5a__all: check { Opt[Proposed, D2c, D3b, D4c, D5a, D6c, Wide, WithStatement] and Assume.on = Every implies O3_Release[relsOf[Proposed], D5a, kinds[D6c, WithStatement]] } for 3
I_O3release_D5a__all: check { Opt[Inventoried, D2c, D3b, D4c, D5a, D6c, Wide, WithStatement] and Assume.on = Every implies O3_Release[relsOf[Inventoried], D5a, kinds[D6c, WithStatement]] } for 3
P_O3release_D5a_against_last_release__M: check { Opt[Proposed, D2c, D3b, D4c, D5a, D6c, Wide, WithStatement] and Assume.on = Charter implies O3_Release[relsOf[Proposed], D5c, kinds[D6c, WithStatement]] } for 3
P_O3release_D5a_against_last_release__all: check { Opt[Proposed, D2c, D3b, D4c, D5a, D6c, Wide, WithStatement] and Assume.on = Every implies O3_Release[relsOf[Proposed], D5c, kinds[D6c, WithStatement]] } for 3
P_O3run_D5b__M: check { Opt[Proposed, D2c, D3b, D4c, D5b, D6c, Wide, WithStatement] and Assume.on = Charter implies O3_Run[runsOf[Proposed], D5b, kinds[D6c, WithStatement]] } for 3
P_O3run_D5b__all: check { Opt[Proposed, D2c, D3b, D4c, D5b, D6c, Wide, WithStatement] and Assume.on = Every implies O3_Run[runsOf[Proposed], D5b, kinds[D6c, WithStatement]] } for 3
I_O3run_D5b__all: check { Opt[Inventoried, D2c, D3b, D4c, D5b, D6c, Wide, WithStatement] and Assume.on = Every implies O3_Run[runsOf[Inventoried], D5b, kinds[D6c, WithStatement]] } for 3
P_O3release_D5b__M: check { Opt[Proposed, D2c, D3b, D4c, D5b, D6c, Wide, WithStatement] and Assume.on = Charter implies O3_Release[relsOf[Proposed], D5b, kinds[D6c, WithStatement]] } for 3
P_O3release_D5b__all: check { Opt[Proposed, D2c, D3b, D4c, D5b, D6c, Wide, WithStatement] and Assume.on = Every implies O3_Release[relsOf[Proposed], D5b, kinds[D6c, WithStatement]] } for 3
I_O3release_D5b__all: check { Opt[Inventoried, D2c, D3b, D4c, D5b, D6c, Wide, WithStatement] and Assume.on = Every implies O3_Release[relsOf[Inventoried], D5b, kinds[D6c, WithStatement]] } for 3
P_O3release_D5b_against_last_release__M: check { Opt[Proposed, D2c, D3b, D4c, D5b, D6c, Wide, WithStatement] and Assume.on = Charter implies O3_Release[relsOf[Proposed], D5c, kinds[D6c, WithStatement]] } for 3
P_O3release_D5b_against_last_release__all: check { Opt[Proposed, D2c, D3b, D4c, D5b, D6c, Wide, WithStatement] and Assume.on = Every implies O3_Release[relsOf[Proposed], D5c, kinds[D6c, WithStatement]] } for 3
P_O3run_D5c__M: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Charter implies O3_Run[runsOf[Proposed], D5c, kinds[D6c, WithStatement]] } for 3
P_O3run_D5c__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O3_Run[runsOf[Proposed], D5c, kinds[D6c, WithStatement]] } for 3
I_O3run_D5c__all: check { Opt[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O3_Run[runsOf[Inventoried], D5c, kinds[D6c, WithStatement]] } for 3
P_O3release_D5c__M: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Charter implies O3_Release[relsOf[Proposed], D5c, kinds[D6c, WithStatement]] } for 3
P_O3release_D5c__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O3_Release[relsOf[Proposed], D5c, kinds[D6c, WithStatement]] } for 3
I_O3release_D5c__all: check { Opt[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O3_Release[relsOf[Inventoried], D5c, kinds[D6c, WithStatement]] } for 3
P_O3run_D6a_O__M: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6a, Wide, OptionOnly] and Assume.on = Charter implies O3_Run[runsOf[Proposed], D5c, kinds[D6a, OptionOnly]] } for 3
P_O3run_D6a_O__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6a, Wide, OptionOnly] and Assume.on = Every implies O3_Run[runsOf[Proposed], D5c, kinds[D6a, OptionOnly]] } for 3
I_O3run_D6a_O__all: check { Opt[Inventoried, D2c, D3b, D4c, D5c, D6a, Wide, OptionOnly] and Assume.on = Every implies O3_Run[runsOf[Inventoried], D5c, kinds[D6a, OptionOnly]] } for 3
P_O3run_D6a_O_against_sentence__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6a, Wide, OptionOnly] and Assume.on = Every implies O3_Run[runsOf[Proposed], D5c, kinds[D6c, WithStatement]] } for 3
P_O3run_D6b_O__M: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6b, Wide, OptionOnly] and Assume.on = Charter implies O3_Run[runsOf[Proposed], D5c, kinds[D6b, OptionOnly]] } for 3
P_O3run_D6b_O__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6b, Wide, OptionOnly] and Assume.on = Every implies O3_Run[runsOf[Proposed], D5c, kinds[D6b, OptionOnly]] } for 3
I_O3run_D6b_O__all: check { Opt[Inventoried, D2c, D3b, D4c, D5c, D6b, Wide, OptionOnly] and Assume.on = Every implies O3_Run[runsOf[Inventoried], D5c, kinds[D6b, OptionOnly]] } for 3
P_O3run_D6b_O_against_sentence__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6b, Wide, OptionOnly] and Assume.on = Every implies O3_Run[runsOf[Proposed], D5c, kinds[D6c, WithStatement]] } for 3
P_O3run_D6c_O__M: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, OptionOnly] and Assume.on = Charter implies O3_Run[runsOf[Proposed], D5c, kinds[D6c, OptionOnly]] } for 3
P_O3run_D6c_O__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, OptionOnly] and Assume.on = Every implies O3_Run[runsOf[Proposed], D5c, kinds[D6c, OptionOnly]] } for 3
I_O3run_D6c_O__all: check { Opt[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, OptionOnly] and Assume.on = Every implies O3_Run[runsOf[Inventoried], D5c, kinds[D6c, OptionOnly]] } for 3
P_O3run_D6c_O_against_sentence__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, OptionOnly] and Assume.on = Every implies O3_Run[runsOf[Proposed], D5c, kinds[D6c, WithStatement]] } for 3
P_O3run_D6a_S__M: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6a, Wide, WithStatement] and Assume.on = Charter implies O3_Run[runsOf[Proposed], D5c, kinds[D6a, WithStatement]] } for 3
P_O3run_D6a_S__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6a, Wide, WithStatement] and Assume.on = Every implies O3_Run[runsOf[Proposed], D5c, kinds[D6a, WithStatement]] } for 3
I_O3run_D6a_S__all: check { Opt[Inventoried, D2c, D3b, D4c, D5c, D6a, Wide, WithStatement] and Assume.on = Every implies O3_Run[runsOf[Inventoried], D5c, kinds[D6a, WithStatement]] } for 3
P_O3run_D6a_S_against_sentence__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6a, Wide, WithStatement] and Assume.on = Every implies O3_Run[runsOf[Proposed], D5c, kinds[D6c, WithStatement]] } for 3
P_O3run_D6b_S__M: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6b, Wide, WithStatement] and Assume.on = Charter implies O3_Run[runsOf[Proposed], D5c, kinds[D6b, WithStatement]] } for 3
P_O3run_D6b_S__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6b, Wide, WithStatement] and Assume.on = Every implies O3_Run[runsOf[Proposed], D5c, kinds[D6b, WithStatement]] } for 3
I_O3run_D6b_S__all: check { Opt[Inventoried, D2c, D3b, D4c, D5c, D6b, Wide, WithStatement] and Assume.on = Every implies O3_Run[runsOf[Inventoried], D5c, kinds[D6b, WithStatement]] } for 3
P_O3run_D6b_S_against_sentence__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6b, Wide, WithStatement] and Assume.on = Every implies O3_Run[runsOf[Proposed], D5c, kinds[D6c, WithStatement]] } for 3
P_O3run_D6c_S__M: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Charter implies O3_Run[runsOf[Proposed], D5c, kinds[D6c, WithStatement]] } for 3
P_O3run_D6c_S__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O3_Run[runsOf[Proposed], D5c, kinds[D6c, WithStatement]] } for 3
I_O3run_D6c_S__all: check { Opt[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O3_Run[runsOf[Inventoried], D5c, kinds[D6c, WithStatement]] } for 3
P_O3run_D6c_S_against_sentence__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O3_Run[runsOf[Proposed], D5c, kinds[D6c, WithStatement]] } for 3
P_O3_D6d_only_weaker__M: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Charter implies O3_OnlyWeaker[runsOf[Proposed], D5c, kinds[D6c, WithStatement]] } for 3
P_O3_D6d_only_weaker__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O3_OnlyWeaker[runsOf[Proposed], D5c, kinds[D6c, WithStatement]] } for 3
P_O4_two__all: check { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every implies O4[2] } for 3

// green can be reached with each option
Reach_D2a_N: run { Opt[Proposed, D2a, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D2a_W: run { Opt[Proposed, D2a, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D2b_N: run { Opt[Proposed, D2b, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D2b_W: run { Opt[Proposed, D2b, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D2c_N: run { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D2c_W: run { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D3a_N: run { Opt[Proposed, D2c, D3a, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D3a_W: run { Opt[Proposed, D2c, D3a, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D3b_N: run { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D3b_W: run { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D3c_N: run { Opt[Proposed, D2c, D3c, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D3c_W: run { Opt[Proposed, D2c, D3c, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D4a_N: run { Opt[Proposed, D2c, D3b, D4a, D5c, D6c, Narrow, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D4a_W: run { Opt[Proposed, D2c, D3b, D4a, D5c, D6c, Wide, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D4b_N: run { Opt[Proposed, D2c, D3b, D4b, D5c, D6c, Narrow, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D4b_W: run { Opt[Proposed, D2c, D3b, D4b, D5c, D6c, Wide, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D4c_N: run { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D4c_W: run { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D5a_N: run { Opt[Proposed, D2c, D3b, D4c, D5a, D6c, Narrow, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D5a_W: run { Opt[Proposed, D2c, D3b, D4c, D5a, D6c, Wide, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D5b_N: run { Opt[Proposed, D2c, D3b, D4c, D5b, D6c, Narrow, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D5b_W: run { Opt[Proposed, D2c, D3b, D4c, D5b, D6c, Wide, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D5c_N: run { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D5c_W: run { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D6a_N: run { Opt[Proposed, D2c, D3b, D4c, D5c, D6a, Narrow, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D6a_W: run { Opt[Proposed, D2c, D3b, D4c, D5c, D6a, Wide, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D6b_N: run { Opt[Proposed, D2c, D3b, D4c, D5c, D6b, Narrow, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D6b_W: run { Opt[Proposed, D2c, D3b, D4c, D5c, D6b, Wide, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D6c_N: run { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and Assume.on = Every and HonestGreen } for 3
Reach_D6c_W: run { Opt[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Every and HonestGreen } for 3
