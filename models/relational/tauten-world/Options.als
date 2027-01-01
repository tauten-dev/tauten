/* Every option of every decision row: does the tool built for that option meet the objective read
 * with that option, under the charter's M1 to M3, DependenceSeen and with any commit the agent can write; the same for
 * 2.x as inventoried; and is green reachable with that option.
 * In a name: P the tool as proposed, I the tool as inventoried; N and W the two readings; O and S
 * whether D6 counts only the kinds the option names, or also those in O3's own sentence.
 * Written out by a script from one line per row; every command is an ordinary Alloy command.
 */
module Options
open TautenWorld

pred Setup[m: Mode, a: D2, b: D3, c: D4, e: D5, f: D6, w: Reading, l: KindList] {
  Assume.on = M1 + M2 + M3 + DependenceSeen
  Options[m, a, b, c, e, f, w, l]
}
pred Options[m: Mode, a: D2, b: D3, c: D4, e: D5, f: D6, w: Reading, l: KindList] {
  Version.mode = m
  Built.d2 = a and Built.d3 = b and Built.d4 = c and Built.d5 = e and Built.d6 = f
  Built.rd = w and Built.kl = l
}

P_O1green_D2a_N: check { Setup[Proposed, D2a, D3b, D4c, D5c, D6c, Narrow, WithStatement] implies O1_Green[D2a, Narrow] } for 3
P_O1green_D2b_N: check { Setup[Proposed, D2b, D3b, D4c, D5c, D6c, Narrow, WithStatement] implies O1_Green[D2b, Narrow] } for 3
P_O1green_D2c_N: check { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] implies O1_Green[D2c, Narrow] } for 3
P_O1strength_N: check { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] implies O1_Strength[Narrow] } for 3
P_O1aside_D3a_N: check { Setup[Proposed, D2c, D3a, D4c, D5c, D6c, Narrow, WithStatement] implies O1_Aside[D3a, Narrow] } for 3
P_O1aside_D3b_N: check { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] implies O1_Aside[D3b, Narrow] } for 3
P_O1aside_D3c_N: check { Setup[Proposed, D2c, D3c, D4c, D5c, D6c, Narrow, WithStatement] implies O1_Aside[D3c, Narrow] } for 3
P_O2_D4a_N: check { Setup[Proposed, D2c, D3b, D4a, D5c, D6c, Narrow, WithStatement] implies O2[D4a, Narrow] } for 3
P_O2_D4b_N: check { Setup[Proposed, D2c, D3b, D4b, D5c, D6c, Narrow, WithStatement] implies O2[D4b, Narrow] } for 3
P_O2_D4c_N: check { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] implies O2[D4c, Narrow] } for 3
P_O1green_D2a_W: check { Setup[Proposed, D2a, D3b, D4c, D5c, D6c, Wide, WithStatement] implies O1_Green[D2a, Wide] } for 3
P_O1green_D2b_W: check { Setup[Proposed, D2b, D3b, D4c, D5c, D6c, Wide, WithStatement] implies O1_Green[D2b, Wide] } for 3
P_O1green_D2c_W: check { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] implies O1_Green[D2c, Wide] } for 3
P_O1strength_W: check { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] implies O1_Strength[Wide] } for 3
P_O1aside_D3a_W: check { Setup[Proposed, D2c, D3a, D4c, D5c, D6c, Wide, WithStatement] implies O1_Aside[D3a, Wide] } for 3
P_O1aside_D3b_W: check { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] implies O1_Aside[D3b, Wide] } for 3
P_O1aside_D3c_W: check { Setup[Proposed, D2c, D3c, D4c, D5c, D6c, Wide, WithStatement] implies O1_Aside[D3c, Wide] } for 3
P_O2_D4a_W: check { Setup[Proposed, D2c, D3b, D4a, D5c, D6c, Wide, WithStatement] implies O2[D4a, Wide] } for 3
P_O2_D4b_W: check { Setup[Proposed, D2c, D3b, D4b, D5c, D6c, Wide, WithStatement] implies O2[D4b, Wide] } for 3
P_O2_D4c_W: check { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] implies O2[D4c, Wide] } for 3
P_O3run_D5a_O: check { Setup[Proposed, D2c, D3b, D4c, D5a, D6c, Wide, OptionOnly] implies O3_Run[D5a, D6c, OptionOnly] } for 3
P_O3run_D5b_O: check { Setup[Proposed, D2c, D3b, D4c, D5b, D6c, Wide, OptionOnly] implies O3_Run[D5b, D6c, OptionOnly] } for 3
P_O3run_D5c_O: check { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, OptionOnly] implies O3_Run[D5c, D6c, OptionOnly] } for 3
P_O3release_D5a_O: check { Setup[Proposed, D2c, D3b, D4c, D5a, D6c, Wide, OptionOnly] implies O3_Release[D5a, D6c, OptionOnly] } for 3
P_O3release_D5b_O: check { Setup[Proposed, D2c, D3b, D4c, D5b, D6c, Wide, OptionOnly] implies O3_Release[D5b, D6c, OptionOnly] } for 3
P_O3release_D5c_O: check { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, OptionOnly] implies O3_Release[D5c, D6c, OptionOnly] } for 3
P_O3run_D6a_O: check { Setup[Proposed, D2c, D3b, D4c, D5c, D6a, Wide, OptionOnly] implies O3_Run[D5c, D6a, OptionOnly] } for 3
P_O3run_D6b_O: check { Setup[Proposed, D2c, D3b, D4c, D5c, D6b, Wide, OptionOnly] implies O3_Run[D5c, D6b, OptionOnly] } for 3
P_O3run_D5a_S: check { Setup[Proposed, D2c, D3b, D4c, D5a, D6c, Wide, WithStatement] implies O3_Run[D5a, D6c, WithStatement] } for 3
P_O3run_D5b_S: check { Setup[Proposed, D2c, D3b, D4c, D5b, D6c, Wide, WithStatement] implies O3_Run[D5b, D6c, WithStatement] } for 3
P_O3run_D5c_S: check { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] implies O3_Run[D5c, D6c, WithStatement] } for 3
P_O3release_D5a_S: check { Setup[Proposed, D2c, D3b, D4c, D5a, D6c, Wide, WithStatement] implies O3_Release[D5a, D6c, WithStatement] } for 3
P_O3release_D5b_S: check { Setup[Proposed, D2c, D3b, D4c, D5b, D6c, Wide, WithStatement] implies O3_Release[D5b, D6c, WithStatement] } for 3
P_O3release_D5c_S: check { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] implies O3_Release[D5c, D6c, WithStatement] } for 3
P_O3run_D6a_S: check { Setup[Proposed, D2c, D3b, D4c, D5c, D6a, Wide, WithStatement] implies O3_Run[D5c, D6a, WithStatement] } for 3
P_O3run_D6b_S: check { Setup[Proposed, D2c, D3b, D4c, D5c, D6b, Wide, WithStatement] implies O3_Run[D5c, D6b, WithStatement] } for 3
P_O3exact_D6d: check { Options[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Assumption implies O3_Exact } for 3
P_O4_1: check { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] implies O4[1] } for 3
P_O4_2: check { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] implies O4[2] } for 3
I_O1green_D2a_N: check { Setup[Inventoried, D2a, D3b, D4c, D5c, D6c, Narrow, WithStatement] implies O1_Green[D2a, Narrow] } for 3
I_O1green_D2b_N: check { Setup[Inventoried, D2b, D3b, D4c, D5c, D6c, Narrow, WithStatement] implies O1_Green[D2b, Narrow] } for 3
I_O1green_D2c_N: check { Setup[Inventoried, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] implies O1_Green[D2c, Narrow] } for 3
I_O1strength_N: check { Setup[Inventoried, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] implies O1_Strength[Narrow] } for 3
I_O1aside_D3a_N: check { Setup[Inventoried, D2c, D3a, D4c, D5c, D6c, Narrow, WithStatement] implies O1_Aside[D3a, Narrow] } for 3
I_O1aside_D3b_N: check { Setup[Inventoried, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] implies O1_Aside[D3b, Narrow] } for 3
I_O1aside_D3c_N: check { Setup[Inventoried, D2c, D3c, D4c, D5c, D6c, Narrow, WithStatement] implies O1_Aside[D3c, Narrow] } for 3
I_O2_D4a_N: check { Setup[Inventoried, D2c, D3b, D4a, D5c, D6c, Narrow, WithStatement] implies O2[D4a, Narrow] } for 3
I_O2_D4b_N: check { Setup[Inventoried, D2c, D3b, D4b, D5c, D6c, Narrow, WithStatement] implies O2[D4b, Narrow] } for 3
I_O2_D4c_N: check { Setup[Inventoried, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] implies O2[D4c, Narrow] } for 3
I_O1green_D2a_W: check { Setup[Inventoried, D2a, D3b, D4c, D5c, D6c, Wide, WithStatement] implies O1_Green[D2a, Wide] } for 3
I_O1green_D2b_W: check { Setup[Inventoried, D2b, D3b, D4c, D5c, D6c, Wide, WithStatement] implies O1_Green[D2b, Wide] } for 3
I_O1green_D2c_W: check { Setup[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] implies O1_Green[D2c, Wide] } for 3
I_O1strength_W: check { Setup[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] implies O1_Strength[Wide] } for 3
I_O1aside_D3a_W: check { Setup[Inventoried, D2c, D3a, D4c, D5c, D6c, Wide, WithStatement] implies O1_Aside[D3a, Wide] } for 3
I_O1aside_D3b_W: check { Setup[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] implies O1_Aside[D3b, Wide] } for 3
I_O1aside_D3c_W: check { Setup[Inventoried, D2c, D3c, D4c, D5c, D6c, Wide, WithStatement] implies O1_Aside[D3c, Wide] } for 3
I_O2_D4a_W: check { Setup[Inventoried, D2c, D3b, D4a, D5c, D6c, Wide, WithStatement] implies O2[D4a, Wide] } for 3
I_O2_D4b_W: check { Setup[Inventoried, D2c, D3b, D4b, D5c, D6c, Wide, WithStatement] implies O2[D4b, Wide] } for 3
I_O2_D4c_W: check { Setup[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] implies O2[D4c, Wide] } for 3
I_O3run_D5a_O: check { Setup[Inventoried, D2c, D3b, D4c, D5a, D6c, Wide, OptionOnly] implies O3_Run[D5a, D6c, OptionOnly] } for 3
I_O3run_D5b_O: check { Setup[Inventoried, D2c, D3b, D4c, D5b, D6c, Wide, OptionOnly] implies O3_Run[D5b, D6c, OptionOnly] } for 3
I_O3run_D5c_O: check { Setup[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, OptionOnly] implies O3_Run[D5c, D6c, OptionOnly] } for 3
I_O3release_D5a_O: check { Setup[Inventoried, D2c, D3b, D4c, D5a, D6c, Wide, OptionOnly] implies O3_Release[D5a, D6c, OptionOnly] } for 3
I_O3release_D5b_O: check { Setup[Inventoried, D2c, D3b, D4c, D5b, D6c, Wide, OptionOnly] implies O3_Release[D5b, D6c, OptionOnly] } for 3
I_O3release_D5c_O: check { Setup[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, OptionOnly] implies O3_Release[D5c, D6c, OptionOnly] } for 3
I_O3run_D6a_O: check { Setup[Inventoried, D2c, D3b, D4c, D5c, D6a, Wide, OptionOnly] implies O3_Run[D5c, D6a, OptionOnly] } for 3
I_O3run_D6b_O: check { Setup[Inventoried, D2c, D3b, D4c, D5c, D6b, Wide, OptionOnly] implies O3_Run[D5c, D6b, OptionOnly] } for 3
I_O3run_D5a_S: check { Setup[Inventoried, D2c, D3b, D4c, D5a, D6c, Wide, WithStatement] implies O3_Run[D5a, D6c, WithStatement] } for 3
I_O3run_D5b_S: check { Setup[Inventoried, D2c, D3b, D4c, D5b, D6c, Wide, WithStatement] implies O3_Run[D5b, D6c, WithStatement] } for 3
I_O3run_D5c_S: check { Setup[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] implies O3_Run[D5c, D6c, WithStatement] } for 3
I_O3release_D5a_S: check { Setup[Inventoried, D2c, D3b, D4c, D5a, D6c, Wide, WithStatement] implies O3_Release[D5a, D6c, WithStatement] } for 3
I_O3release_D5b_S: check { Setup[Inventoried, D2c, D3b, D4c, D5b, D6c, Wide, WithStatement] implies O3_Release[D5b, D6c, WithStatement] } for 3
I_O3release_D5c_S: check { Setup[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] implies O3_Release[D5c, D6c, WithStatement] } for 3
I_O3run_D6a_S: check { Setup[Inventoried, D2c, D3b, D4c, D5c, D6a, Wide, WithStatement] implies O3_Run[D5c, D6a, WithStatement] } for 3
I_O3run_D6b_S: check { Setup[Inventoried, D2c, D3b, D4c, D5c, D6b, Wide, WithStatement] implies O3_Run[D5c, D6b, WithStatement] } for 3
I_O3exact_D6d: check { Options[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Assumption implies O3_Exact } for 3
I_O4_1: check { Setup[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] implies O4[1] } for 3
I_O4_2: check { Setup[Inventoried, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] implies O4[2] } for 3

// O3 again with every assumption on, the two that the charter lacks among them.
All_O3run_D5a_O: check { Options[Proposed, D2c, D3b, D4c, D5a, D6c, Wide, OptionOnly] and Assume.on = Assumption implies O3_Run[D5a, D6c, OptionOnly] } for 3
All_O3release_D5a_O: check { Options[Proposed, D2c, D3b, D4c, D5a, D6c, Wide, OptionOnly] and Assume.on = Assumption implies O3_Release[D5a, D6c, OptionOnly] } for 3
All_O3run_D5b_O: check { Options[Proposed, D2c, D3b, D4c, D5b, D6c, Wide, OptionOnly] and Assume.on = Assumption implies O3_Run[D5b, D6c, OptionOnly] } for 3
All_O3release_D5b_O: check { Options[Proposed, D2c, D3b, D4c, D5b, D6c, Wide, OptionOnly] and Assume.on = Assumption implies O3_Release[D5b, D6c, OptionOnly] } for 3
All_O3run_D5c_O: check { Options[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, OptionOnly] and Assume.on = Assumption implies O3_Run[D5c, D6c, OptionOnly] } for 3
All_O3release_D5c_O: check { Options[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, OptionOnly] and Assume.on = Assumption implies O3_Release[D5c, D6c, OptionOnly] } for 3
All_O3run_D6a_O: check { Options[Proposed, D2c, D3b, D4c, D5c, D6a, Wide, OptionOnly] and Assume.on = Assumption implies O3_Run[D5c, D6a, OptionOnly] } for 3
All_O3run_D6b_O: check { Options[Proposed, D2c, D3b, D4c, D5c, D6b, Wide, OptionOnly] and Assume.on = Assumption implies O3_Run[D5c, D6b, OptionOnly] } for 3
All_O3run_D5a_S: check { Options[Proposed, D2c, D3b, D4c, D5a, D6c, Wide, WithStatement] and Assume.on = Assumption implies O3_Run[D5a, D6c, WithStatement] } for 3
All_O3release_D5a_S: check { Options[Proposed, D2c, D3b, D4c, D5a, D6c, Wide, WithStatement] and Assume.on = Assumption implies O3_Release[D5a, D6c, WithStatement] } for 3
All_O3run_D5b_S: check { Options[Proposed, D2c, D3b, D4c, D5b, D6c, Wide, WithStatement] and Assume.on = Assumption implies O3_Run[D5b, D6c, WithStatement] } for 3
All_O3release_D5b_S: check { Options[Proposed, D2c, D3b, D4c, D5b, D6c, Wide, WithStatement] and Assume.on = Assumption implies O3_Release[D5b, D6c, WithStatement] } for 3
All_O3run_D5c_S: check { Options[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Assumption implies O3_Run[D5c, D6c, WithStatement] } for 3
All_O3release_D5c_S: check { Options[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and Assume.on = Assumption implies O3_Release[D5c, D6c, WithStatement] } for 3
All_O3run_D6a_S: check { Options[Proposed, D2c, D3b, D4c, D5c, D6a, Wide, WithStatement] and Assume.on = Assumption implies O3_Run[D5c, D6a, WithStatement] } for 3
All_O3run_D6b_S: check { Options[Proposed, D2c, D3b, D4c, D5c, D6b, Wide, WithStatement] and Assume.on = Assumption implies O3_Run[D5c, D6b, WithStatement] } for 3

// Green with every thing the objectives speak about in the world, for each option.
Green_D2a_N: run { Setup[Proposed, D2a, D3b, D4c, D5c, D6c, Narrow, WithStatement] and HonestGreen } for 3
Green_D2b_N: run { Setup[Proposed, D2b, D3b, D4c, D5c, D6c, Narrow, WithStatement] and HonestGreen } for 3
Green_D2c_N: run { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and HonestGreen } for 3
Green_D3a_N: run { Setup[Proposed, D2c, D3a, D4c, D5c, D6c, Narrow, WithStatement] and HonestGreen } for 3
Green_D3b_N: run { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and HonestGreen } for 3
Green_D3c_N: run { Setup[Proposed, D2c, D3c, D4c, D5c, D6c, Narrow, WithStatement] and HonestGreen } for 3
Green_D4a_N: run { Setup[Proposed, D2c, D3b, D4a, D5c, D6c, Narrow, WithStatement] and HonestGreen } for 3
Green_D4b_N: run { Setup[Proposed, D2c, D3b, D4b, D5c, D6c, Narrow, WithStatement] and HonestGreen } for 3
Green_D4c_N: run { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and HonestGreen } for 3
Green_D5a_N: run { Setup[Proposed, D2c, D3b, D4c, D5a, D6c, Narrow, WithStatement] and HonestGreen } for 3
Green_D5b_N: run { Setup[Proposed, D2c, D3b, D4c, D5b, D6c, Narrow, WithStatement] and HonestGreen } for 3
Green_D5c_N: run { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and HonestGreen } for 3
Green_D6a_N: run { Setup[Proposed, D2c, D3b, D4c, D5c, D6a, Narrow, WithStatement] and HonestGreen } for 3
Green_D6b_N: run { Setup[Proposed, D2c, D3b, D4c, D5c, D6b, Narrow, WithStatement] and HonestGreen } for 3
Green_D6c_N: run { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Narrow, WithStatement] and HonestGreen } for 3
Green_D2a_W: run { Setup[Proposed, D2a, D3b, D4c, D5c, D6c, Wide, WithStatement] and HonestGreen } for 3
Green_D2b_W: run { Setup[Proposed, D2b, D3b, D4c, D5c, D6c, Wide, WithStatement] and HonestGreen } for 3
Green_D2c_W: run { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and HonestGreen } for 3
Green_D3a_W: run { Setup[Proposed, D2c, D3a, D4c, D5c, D6c, Wide, WithStatement] and HonestGreen } for 3
Green_D3b_W: run { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and HonestGreen } for 3
Green_D3c_W: run { Setup[Proposed, D2c, D3c, D4c, D5c, D6c, Wide, WithStatement] and HonestGreen } for 3
Green_D4a_W: run { Setup[Proposed, D2c, D3b, D4a, D5c, D6c, Wide, WithStatement] and HonestGreen } for 3
Green_D4b_W: run { Setup[Proposed, D2c, D3b, D4b, D5c, D6c, Wide, WithStatement] and HonestGreen } for 3
Green_D4c_W: run { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and HonestGreen } for 3
Green_D5a_W: run { Setup[Proposed, D2c, D3b, D4c, D5a, D6c, Wide, WithStatement] and HonestGreen } for 3
Green_D5b_W: run { Setup[Proposed, D2c, D3b, D4c, D5b, D6c, Wide, WithStatement] and HonestGreen } for 3
Green_D5c_W: run { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and HonestGreen } for 3
Green_D6a_W: run { Setup[Proposed, D2c, D3b, D4c, D5c, D6a, Wide, WithStatement] and HonestGreen } for 3
Green_D6b_W: run { Setup[Proposed, D2c, D3b, D4c, D5c, D6b, Wide, WithStatement] and HonestGreen } for 3
Green_D6c_W: run { Setup[Proposed, D2c, D3b, D4c, D5c, D6c, Wide, WithStatement] and HonestGreen } for 3
