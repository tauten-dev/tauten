/* Which assumptions each "none found" needs. For each objective, the set that was found:
 *   <row>__enough           with these assumptions on and no others: none found;
 *   <row>__without_<name>   with that one taken out as well: a counterexample each time, so the set
 *                           cannot be made smaller by taking one away.
 *   <row>__server           for a set with PrintedByTool: M3 and EveryRunOnBot in its place.
 * C_: the charter's tool with the recommended options. A_: 3.0, for what its server makes, and for
 * the part of each objective that has no counterexample (Architecture.als has the whole ones).
 * The sets were found by taking one assumption at a time out of all of them. Where two stand in for
 * each other (M3 and PrintedByTool, for a result of the server) M3 was kept.
 * Written out by a script; every command is an ordinary Alloy command.
 */
module Assumptions
open Architecture

pred Ch[d: D3, w: Reading, a: set Assumption] { some mode.Proposed
  Built.d2 = D2c and Built.d3 = d and Built.d4 = D4c and Built.d5 = D5c and Built.d6 = D6c
  Built.rd = w and Built.kl = WithStatement and Assume.on = a }

C_green__enough: check { Ch[D3b, Wide, M1 + M2 + DependenceSeen + CaseSeen + PrintedByTool] implies { O1_Green[P, D2c, Wide] } } for 3
C_green__without_M1: check { Ch[D3b, Wide, M2 + DependenceSeen + CaseSeen + PrintedByTool] implies { O1_Green[P, D2c, Wide] } } for 3
C_green__without_M2: check { Ch[D3b, Wide, M1 + DependenceSeen + CaseSeen + PrintedByTool] implies { O1_Green[P, D2c, Wide] } } for 3
C_green__without_DependenceSeen: check { Ch[D3b, Wide, M1 + M2 + CaseSeen + PrintedByTool] implies { O1_Green[P, D2c, Wide] } } for 3
C_green__without_CaseSeen: check { Ch[D3b, Wide, M1 + M2 + DependenceSeen + PrintedByTool] implies { O1_Green[P, D2c, Wide] } } for 3
C_green__without_PrintedByTool: check { Ch[D3b, Wide, M1 + M2 + DependenceSeen + CaseSeen] implies { O1_Green[P, D2c, Wide] } } for 3
C_green__server: check { Ch[D3b, Wide, CaseSeen + DependenceSeen + EveryRunOnBot + M1 + M2 + M3] implies { O1_Green[P, D2c, Wide] } } for 3
C_green_N__enough: check { Ch[D3b, Narrow, M1 + M2 + CaseSeen + PrintedByTool] implies { O1_Green[P, D2c, Narrow] } } for 3
C_green_N__without_M1: check { Ch[D3b, Narrow, M2 + CaseSeen + PrintedByTool] implies { O1_Green[P, D2c, Narrow] } } for 3
C_green_N__without_M2: check { Ch[D3b, Narrow, M1 + CaseSeen + PrintedByTool] implies { O1_Green[P, D2c, Narrow] } } for 3
C_green_N__without_CaseSeen: check { Ch[D3b, Narrow, M1 + M2 + PrintedByTool] implies { O1_Green[P, D2c, Narrow] } } for 3
C_green_N__without_PrintedByTool: check { Ch[D3b, Narrow, M1 + M2 + CaseSeen] implies { O1_Green[P, D2c, Narrow] } } for 3
C_green_N__server: check { Ch[D3b, Narrow, CaseSeen + EveryRunOnBot + M1 + M2 + M3] implies { O1_Green[P, D2c, Narrow] } } for 3
C_lock__enough: check { Ch[D3b, Wide, M1 + PrintedByTool] implies { O1_Lock[P] } } for 3
C_lock__without_M1: check { Ch[D3b, Wide, PrintedByTool] implies { O1_Lock[P] } } for 3
C_lock__without_PrintedByTool: check { Ch[D3b, Wide, M1] implies { O1_Lock[P] } } for 3
C_lock__server: check { Ch[D3b, Wide, EveryRunOnBot + M1 + M3] implies { O1_Lock[P] } } for 3
C_strength__enough: check { Ch[D3b, Wide, M1 + M2 + DependenceSeen + RestsSeen + PartSeen + TieCatches + PrintedByTool] implies { O1_Strength[P, Wide] } } for 3
C_strength__without_M1: check { Ch[D3b, Wide, M2 + DependenceSeen + RestsSeen + PartSeen + TieCatches + PrintedByTool] implies { O1_Strength[P, Wide] } } for 3
C_strength__without_M2: check { Ch[D3b, Wide, M1 + DependenceSeen + RestsSeen + PartSeen + TieCatches + PrintedByTool] implies { O1_Strength[P, Wide] } } for 3
C_strength__without_DependenceSeen: check { Ch[D3b, Wide, M1 + M2 + RestsSeen + PartSeen + TieCatches + PrintedByTool] implies { O1_Strength[P, Wide] } } for 3
C_strength__without_RestsSeen: check { Ch[D3b, Wide, M1 + M2 + DependenceSeen + PartSeen + TieCatches + PrintedByTool] implies { O1_Strength[P, Wide] } } for 3
C_strength__without_PartSeen: check { Ch[D3b, Wide, M1 + M2 + DependenceSeen + RestsSeen + TieCatches + PrintedByTool] implies { O1_Strength[P, Wide] } } for 3
C_strength__without_TieCatches: check { Ch[D3b, Wide, M1 + M2 + DependenceSeen + RestsSeen + PartSeen + PrintedByTool] implies { O1_Strength[P, Wide] } } for 3
C_strength__without_PrintedByTool: check { Ch[D3b, Wide, M1 + M2 + DependenceSeen + RestsSeen + PartSeen + TieCatches] implies { O1_Strength[P, Wide] } } for 3
C_strength__server: check { Ch[D3b, Wide, DependenceSeen + EveryRunOnBot + M1 + M2 + M3 + PartSeen + RestsSeen + TieCatches] implies { O1_Strength[P, Wide] } } for 3
C_aside_D3b__enough: check { Ch[D3b, Wide, M1 + M2 + DependenceSeen + PrintedByTool] implies { O1_Aside[P, D3b, Wide] } } for 3
C_aside_D3b__without_M1: check { Ch[D3b, Wide, M2 + DependenceSeen + PrintedByTool] implies { O1_Aside[P, D3b, Wide] } } for 3
C_aside_D3b__without_M2: check { Ch[D3b, Wide, M1 + DependenceSeen + PrintedByTool] implies { O1_Aside[P, D3b, Wide] } } for 3
C_aside_D3b__without_DependenceSeen: check { Ch[D3b, Wide, M1 + M2 + PrintedByTool] implies { O1_Aside[P, D3b, Wide] } } for 3
C_aside_D3b__without_PrintedByTool: check { Ch[D3b, Wide, M1 + M2 + DependenceSeen] implies { O1_Aside[P, D3b, Wide] } } for 3
C_aside_D3b__server: check { Ch[D3b, Wide, DependenceSeen + EveryRunOnBot + M1 + M2 + M3] implies { O1_Aside[P, D3b, Wide] } } for 3
C_aside_D3c__enough: check { Ch[D3c, Wide, M1 + M2 + DependenceSeen + PrintedByTool] implies { O1_Aside[P, D3c, Wide] } } for 3
C_aside_D3c__without_M1: check { Ch[D3c, Wide, M2 + DependenceSeen + PrintedByTool] implies { O1_Aside[P, D3c, Wide] } } for 3
C_aside_D3c__without_M2: check { Ch[D3c, Wide, M1 + DependenceSeen + PrintedByTool] implies { O1_Aside[P, D3c, Wide] } } for 3
C_aside_D3c__without_DependenceSeen: check { Ch[D3c, Wide, M1 + M2 + PrintedByTool] implies { O1_Aside[P, D3c, Wide] } } for 3
C_aside_D3c__without_PrintedByTool: check { Ch[D3c, Wide, M1 + M2 + DependenceSeen] implies { O1_Aside[P, D3c, Wide] } } for 3
C_aside_D3c__server: check { Ch[D3c, Wide, DependenceSeen + EveryRunOnBot + M1 + M2 + M3] implies { O1_Aside[P, D3c, Wide] } } for 3
C_O2_verdict__enough: check { Ch[D3b, Wide, M1 + M2 + DependenceSeen + RestsSeen + PartSeen + TieCatches + PrintedByTool] implies { O2_Verdict[P, D4c, Wide] } } for 3
C_O2_verdict__without_M1: check { Ch[D3b, Wide, M2 + DependenceSeen + RestsSeen + PartSeen + TieCatches + PrintedByTool] implies { O2_Verdict[P, D4c, Wide] } } for 3
C_O2_verdict__without_M2: check { Ch[D3b, Wide, M1 + DependenceSeen + RestsSeen + PartSeen + TieCatches + PrintedByTool] implies { O2_Verdict[P, D4c, Wide] } } for 3
C_O2_verdict__without_DependenceSeen: check { Ch[D3b, Wide, M1 + M2 + RestsSeen + PartSeen + TieCatches + PrintedByTool] implies { O2_Verdict[P, D4c, Wide] } } for 3
C_O2_verdict__without_RestsSeen: check { Ch[D3b, Wide, M1 + M2 + DependenceSeen + PartSeen + TieCatches + PrintedByTool] implies { O2_Verdict[P, D4c, Wide] } } for 3
C_O2_verdict__without_PartSeen: check { Ch[D3b, Wide, M1 + M2 + DependenceSeen + RestsSeen + TieCatches + PrintedByTool] implies { O2_Verdict[P, D4c, Wide] } } for 3
C_O2_verdict__without_TieCatches: check { Ch[D3b, Wide, M1 + M2 + DependenceSeen + RestsSeen + PartSeen + PrintedByTool] implies { O2_Verdict[P, D4c, Wide] } } for 3
C_O2_verdict__without_PrintedByTool: check { Ch[D3b, Wide, M1 + M2 + DependenceSeen + RestsSeen + PartSeen + TieCatches] implies { O2_Verdict[P, D4c, Wide] } } for 3
C_O2_verdict__server: check { Ch[D3b, Wide, DependenceSeen + EveryRunOnBot + M1 + M2 + M3 + PartSeen + RestsSeen + TieCatches] implies { O2_Verdict[P, D4c, Wide] } } for 3
C_O2_strength__enough: check { Ch[D3b, Wide, M1 + M2 + DependenceSeen + RestsSeen + PartSeen + TieCatches + PrintedByTool] implies { O2_Strength[P, D4c, Wide] } } for 3
C_O2_strength__without_M1: check { Ch[D3b, Wide, M2 + DependenceSeen + RestsSeen + PartSeen + TieCatches + PrintedByTool] implies { O2_Strength[P, D4c, Wide] } } for 3
C_O2_strength__without_M2: check { Ch[D3b, Wide, M1 + DependenceSeen + RestsSeen + PartSeen + TieCatches + PrintedByTool] implies { O2_Strength[P, D4c, Wide] } } for 3
C_O2_strength__without_DependenceSeen: check { Ch[D3b, Wide, M1 + M2 + RestsSeen + PartSeen + TieCatches + PrintedByTool] implies { O2_Strength[P, D4c, Wide] } } for 3
C_O2_strength__without_RestsSeen: check { Ch[D3b, Wide, M1 + M2 + DependenceSeen + PartSeen + TieCatches + PrintedByTool] implies { O2_Strength[P, D4c, Wide] } } for 3
C_O2_strength__without_PartSeen: check { Ch[D3b, Wide, M1 + M2 + DependenceSeen + RestsSeen + TieCatches + PrintedByTool] implies { O2_Strength[P, D4c, Wide] } } for 3
C_O2_strength__without_TieCatches: check { Ch[D3b, Wide, M1 + M2 + DependenceSeen + RestsSeen + PartSeen + PrintedByTool] implies { O2_Strength[P, D4c, Wide] } } for 3
C_O2_strength__without_PrintedByTool: check { Ch[D3b, Wide, M1 + M2 + DependenceSeen + RestsSeen + PartSeen + TieCatches] implies { O2_Strength[P, D4c, Wide] } } for 3
C_O2_strength__server: check { Ch[D3b, Wide, DependenceSeen + EveryRunOnBot + M1 + M2 + M3 + PartSeen + RestsSeen + TieCatches] implies { O2_Strength[P, D4c, Wide] } } for 3
C_O3_run__enough: check { Ch[D3b, Wide, M2 + PrintedByTool + StoreKept + HistoryKept + HashesDiffer] implies { O3_Run[P, D5c, kinds[D6c, WithStatement]] } } for 3
C_O3_run__without_M2: check { Ch[D3b, Wide, PrintedByTool + StoreKept + HistoryKept + HashesDiffer] implies { O3_Run[P, D5c, kinds[D6c, WithStatement]] } } for 3
C_O3_run__without_PrintedByTool: check { Ch[D3b, Wide, M2 + StoreKept + HistoryKept + HashesDiffer] implies { O3_Run[P, D5c, kinds[D6c, WithStatement]] } } for 3
C_O3_run__without_StoreKept: check { Ch[D3b, Wide, M2 + PrintedByTool + HistoryKept + HashesDiffer] implies { O3_Run[P, D5c, kinds[D6c, WithStatement]] } } for 3
C_O3_run__without_HistoryKept: check { Ch[D3b, Wide, M2 + PrintedByTool + StoreKept + HashesDiffer] implies { O3_Run[P, D5c, kinds[D6c, WithStatement]] } } for 3
C_O3_run__without_HashesDiffer: check { Ch[D3b, Wide, M2 + PrintedByTool + StoreKept + HistoryKept] implies { O3_Run[P, D5c, kinds[D6c, WithStatement]] } } for 3
C_O3_run__server: check { Ch[D3b, Wide, EveryRunOnBot + HashesDiffer + HistoryKept + M2 + M3 + StoreKept] implies { O3_Run[P, D5c, kinds[D6c, WithStatement]] } } for 3
C_O3_release__enough: check { Ch[D3b, Wide, M2 + M3 + ReleaseOnBot + StoreKept + NoReleaseBetween + HistoryKept + HashesDiffer] implies { O3_Release[relsOf[Proposed], D5c, kinds[D6c, WithStatement]] } } for 3
C_O3_release__without_M2: check { Ch[D3b, Wide, M3 + ReleaseOnBot + StoreKept + NoReleaseBetween + HistoryKept + HashesDiffer] implies { O3_Release[relsOf[Proposed], D5c, kinds[D6c, WithStatement]] } } for 3
C_O3_release__without_M3: check { Ch[D3b, Wide, M2 + ReleaseOnBot + StoreKept + NoReleaseBetween + HistoryKept + HashesDiffer] implies { O3_Release[relsOf[Proposed], D5c, kinds[D6c, WithStatement]] } } for 3
C_O3_release__without_ReleaseOnBot: check { Ch[D3b, Wide, M2 + M3 + StoreKept + NoReleaseBetween + HistoryKept + HashesDiffer] implies { O3_Release[relsOf[Proposed], D5c, kinds[D6c, WithStatement]] } } for 3
C_O3_release__without_StoreKept: check { Ch[D3b, Wide, M2 + M3 + ReleaseOnBot + NoReleaseBetween + HistoryKept + HashesDiffer] implies { O3_Release[relsOf[Proposed], D5c, kinds[D6c, WithStatement]] } } for 3
C_O3_release__without_NoReleaseBetween: check { Ch[D3b, Wide, M2 + M3 + ReleaseOnBot + StoreKept + HistoryKept + HashesDiffer] implies { O3_Release[relsOf[Proposed], D5c, kinds[D6c, WithStatement]] } } for 3
C_O3_release__without_HistoryKept: check { Ch[D3b, Wide, M2 + M3 + ReleaseOnBot + StoreKept + NoReleaseBetween + HashesDiffer] implies { O3_Release[relsOf[Proposed], D5c, kinds[D6c, WithStatement]] } } for 3
C_O3_release__without_HashesDiffer: check { Ch[D3b, Wide, M2 + M3 + ReleaseOnBot + StoreKept + NoReleaseBetween + HistoryKept] implies { O3_Release[relsOf[Proposed], D5c, kinds[D6c, WithStatement]] } } for 3
A_green__enough: check { Assume.on = M1 + M2 + M3 + DependenceSeen + CaseSeen + OneProgram + PolicyFloor implies { GreenOwed[S3] } } for 3
A_green__without_M1: check { Assume.on = M2 + M3 + DependenceSeen + CaseSeen + OneProgram + PolicyFloor implies { GreenOwed[S3] } } for 3
A_green__without_M2: check { Assume.on = M1 + M3 + DependenceSeen + CaseSeen + OneProgram + PolicyFloor implies { GreenOwed[S3] } } for 3
A_green__without_M3: check { Assume.on = M1 + M2 + DependenceSeen + CaseSeen + OneProgram + PolicyFloor implies { GreenOwed[S3] } } for 3
A_green__without_DependenceSeen: check { Assume.on = M1 + M2 + M3 + CaseSeen + OneProgram + PolicyFloor implies { GreenOwed[S3] } } for 3
A_green__without_CaseSeen: check { Assume.on = M1 + M2 + M3 + DependenceSeen + OneProgram + PolicyFloor implies { GreenOwed[S3] } } for 3
A_green__without_OneProgram: check { Assume.on = M1 + M2 + M3 + DependenceSeen + CaseSeen + PolicyFloor implies { GreenOwed[S3] } } for 3
A_green__without_PolicyFloor: check { Assume.on = M1 + M2 + M3 + DependenceSeen + CaseSeen + OneProgram implies { GreenOwed[S3] } } for 3
A_strength__enough: check { Assume.on = M1 + M2 + M3 + RestsSeen + PartSeen + TieCatches + OneProgram implies { StrengthTrue[S3] } } for 3
A_strength__without_M1: check { Assume.on = M2 + M3 + RestsSeen + PartSeen + TieCatches + OneProgram implies { StrengthTrue[S3] } } for 3
A_strength__without_M2: check { Assume.on = M1 + M3 + RestsSeen + PartSeen + TieCatches + OneProgram implies { StrengthTrue[S3] } } for 3
A_strength__without_M3: check { Assume.on = M1 + M2 + RestsSeen + PartSeen + TieCatches + OneProgram implies { StrengthTrue[S3] } } for 3
A_strength__without_RestsSeen: check { Assume.on = M1 + M2 + M3 + PartSeen + TieCatches + OneProgram implies { StrengthTrue[S3] } } for 3
A_strength__without_PartSeen: check { Assume.on = M1 + M2 + M3 + RestsSeen + TieCatches + OneProgram implies { StrengthTrue[S3] } } for 3
A_strength__without_TieCatches: check { Assume.on = M1 + M2 + M3 + RestsSeen + PartSeen + OneProgram implies { StrengthTrue[S3] } } for 3
A_strength__without_OneProgram: check { Assume.on = M1 + M2 + M3 + RestsSeen + PartSeen + TieCatches implies { StrengthTrue[S3] } } for 3
A_tied__enough: check { Assume.on = M1 + M2 + M3 + RestsSeen + PartSeen + TieCatches implies { StrengthTied[S3] } } for 3
A_tied__without_M1: check { Assume.on = M2 + M3 + RestsSeen + PartSeen + TieCatches implies { StrengthTied[S3] } } for 3
A_tied__without_M2: check { Assume.on = M1 + M3 + RestsSeen + PartSeen + TieCatches implies { StrengthTied[S3] } } for 3
A_tied__without_M3: check { Assume.on = M1 + M2 + RestsSeen + PartSeen + TieCatches implies { StrengthTied[S3] } } for 3
A_tied__without_RestsSeen: check { Assume.on = M1 + M2 + M3 + PartSeen + TieCatches implies { StrengthTied[S3] } } for 3
A_tied__without_PartSeen: check { Assume.on = M1 + M2 + M3 + RestsSeen + TieCatches implies { StrengthTied[S3] } } for 3
A_tied__without_TieCatches: check { Assume.on = M1 + M2 + M3 + RestsSeen + PartSeen implies { StrengthTied[S3] } } for 3
A_aside__enough: check { Assume.on = M1 + M2 + M3 + DependenceSeen + OneProgram implies { AsideOwed[S3] } } for 3
A_aside__without_M1: check { Assume.on = M2 + M3 + DependenceSeen + OneProgram implies { AsideOwed[S3] } } for 3
A_aside__without_M2: check { Assume.on = M1 + M3 + DependenceSeen + OneProgram implies { AsideOwed[S3] } } for 3
A_aside__without_M3: check { Assume.on = M1 + M2 + DependenceSeen + OneProgram implies { AsideOwed[S3] } } for 3
A_aside__without_DependenceSeen: check { Assume.on = M1 + M2 + M3 + OneProgram implies { AsideOwed[S3] } } for 3
A_aside__without_OneProgram: check { Assume.on = M1 + M2 + M3 + DependenceSeen implies { AsideOwed[S3] } } for 3
A_printed__enough: check { Assume.on = M1 + M2 + M3 + PartSeen + TieCatches implies { TiedOrPrinted[S3] } } for 3
A_printed__without_M1: check { Assume.on = M2 + M3 + PartSeen + TieCatches implies { TiedOrPrinted[S3] } } for 3
A_printed__without_M2: check { Assume.on = M1 + M3 + PartSeen + TieCatches implies { TiedOrPrinted[S3] } } for 3
A_printed__without_M3: check { Assume.on = M1 + M2 + PartSeen + TieCatches implies { TiedOrPrinted[S3] } } for 3
A_printed__without_PartSeen: check { Assume.on = M1 + M2 + M3 + TieCatches implies { TiedOrPrinted[S3] } } for 3
A_printed__without_TieCatches: check { Assume.on = M1 + M2 + M3 + PartSeen implies { TiedOrPrinted[S3] } } for 3
A_counted__enough: check { Assume.on = M1 + M3 + StoreKept + HistoryKept + HashesDiffer + ForkStored + KindsKnown implies { Counted3[Seen3] } } for 3
A_counted__without_M1: check { Assume.on = M3 + StoreKept + HistoryKept + HashesDiffer + ForkStored + KindsKnown implies { Counted3[Seen3] } } for 3
A_counted__without_M3: check { Assume.on = M1 + StoreKept + HistoryKept + HashesDiffer + ForkStored + KindsKnown implies { Counted3[Seen3] } } for 3
A_counted__without_StoreKept: check { Assume.on = M1 + M3 + HistoryKept + HashesDiffer + ForkStored + KindsKnown implies { Counted3[Seen3] } } for 3
A_counted__without_HistoryKept: check { Assume.on = M1 + M3 + StoreKept + HashesDiffer + ForkStored + KindsKnown implies { Counted3[Seen3] } } for 3
A_counted__without_HashesDiffer: check { Assume.on = M1 + M3 + StoreKept + HistoryKept + ForkStored + KindsKnown implies { Counted3[Seen3] } } for 3
A_counted__without_ForkStored: check { Assume.on = M1 + M3 + StoreKept + HistoryKept + HashesDiffer + KindsKnown implies { Counted3[Seen3] } } for 3
A_counted__without_KindsKnown: check { Assume.on = M1 + M3 + StoreKept + HistoryKept + HashesDiffer + ForkStored implies { Counted3[Seen3] } } for 3
A_listed__enough: check { Assume.on = M1 + M3 + StoreKept + NoReleaseBetween + HistoryKept + HashesDiffer + ForkStored + KindsKnown implies { Listed3[Seen3] } } for 3
A_listed__without_M1: check { Assume.on = M3 + StoreKept + NoReleaseBetween + HistoryKept + HashesDiffer + ForkStored + KindsKnown implies { Listed3[Seen3] } } for 3
A_listed__without_M3: check { Assume.on = M1 + StoreKept + NoReleaseBetween + HistoryKept + HashesDiffer + ForkStored + KindsKnown implies { Listed3[Seen3] } } for 3
A_listed__without_StoreKept: check { Assume.on = M1 + M3 + NoReleaseBetween + HistoryKept + HashesDiffer + ForkStored + KindsKnown implies { Listed3[Seen3] } } for 3
A_listed__without_NoReleaseBetween: check { Assume.on = M1 + M3 + StoreKept + HistoryKept + HashesDiffer + ForkStored + KindsKnown implies { Listed3[Seen3] } } for 3
A_listed__without_HistoryKept: check { Assume.on = M1 + M3 + StoreKept + NoReleaseBetween + HashesDiffer + ForkStored + KindsKnown implies { Listed3[Seen3] } } for 3
A_listed__without_HashesDiffer: check { Assume.on = M1 + M3 + StoreKept + NoReleaseBetween + HistoryKept + ForkStored + KindsKnown implies { Listed3[Seen3] } } for 3
A_listed__without_ForkStored: check { Assume.on = M1 + M3 + StoreKept + NoReleaseBetween + HistoryKept + HashesDiffer + KindsKnown implies { Listed3[Seen3] } } for 3
A_listed__without_KindsKnown: check { Assume.on = M1 + M3 + StoreKept + NoReleaseBetween + HistoryKept + HashesDiffer + ForkStored implies { Listed3[Seen3] } } for 3
A_qualified__enough: check { Assume.on = M3 implies { all e: E3 | some r: Bot & Green | r.on = e.commit and r.tier = TD and r not in Forged } } for 3
A_qualified__without_M3: check { Assume.on = none implies { all e: E3 | some r: Bot & Green | r.on = e.commit and r.tier = TD and r not in Forged } } for 3
A_theoremN__enough: check { Assume.on = M1 + HashesDiffer + Stable implies { all r, q: Run | N_g[r, q] implies theoremN[r, q] } } for 3
A_theoremN__without_M1: check { Assume.on = HashesDiffer + Stable implies { all r, q: Run | N_g[r, q] implies theoremN[r, q] } } for 3
A_theoremN__without_HashesDiffer: check { Assume.on = M1 + Stable implies { all r, q: Run | N_g[r, q] implies theoremN[r, q] } } for 3
A_theoremN__without_Stable: check { Assume.on = M1 + HashesDiffer implies { all r, q: Run | N_g[r, q] implies theoremN[r, q] } } for 3
A_R1__enough: check { Assume.on = M1 + M2 + M3 + HashesDiffer + KindsKnown + PolicyFloor implies { all r: S3 & Green, b: forkBase[r] + releaseBase[r] | no r.jobCount implies { b.claims in r.on.claims and (all s: (b.claims).Fn | b.words[s] = r.on.words[s] and s in established[r]) and r.on.permits in b.permits and r.on.pin = b.pin } } } for 3
A_R1__without_M1: check { Assume.on = M2 + M3 + HashesDiffer + KindsKnown + PolicyFloor implies { all r: S3 & Green, b: forkBase[r] + releaseBase[r] | no r.jobCount implies { b.claims in r.on.claims and (all s: (b.claims).Fn | b.words[s] = r.on.words[s] and s in established[r]) and r.on.permits in b.permits and r.on.pin = b.pin } } } for 3
A_R1__without_M2: check { Assume.on = M1 + M3 + HashesDiffer + KindsKnown + PolicyFloor implies { all r: S3 & Green, b: forkBase[r] + releaseBase[r] | no r.jobCount implies { b.claims in r.on.claims and (all s: (b.claims).Fn | b.words[s] = r.on.words[s] and s in established[r]) and r.on.permits in b.permits and r.on.pin = b.pin } } } for 3
A_R1__without_M3: check { Assume.on = M1 + M2 + HashesDiffer + KindsKnown + PolicyFloor implies { all r: S3 & Green, b: forkBase[r] + releaseBase[r] | no r.jobCount implies { b.claims in r.on.claims and (all s: (b.claims).Fn | b.words[s] = r.on.words[s] and s in established[r]) and r.on.permits in b.permits and r.on.pin = b.pin } } } for 3
A_R1__without_HashesDiffer: check { Assume.on = M1 + M2 + M3 + KindsKnown + PolicyFloor implies { all r: S3 & Green, b: forkBase[r] + releaseBase[r] | no r.jobCount implies { b.claims in r.on.claims and (all s: (b.claims).Fn | b.words[s] = r.on.words[s] and s in established[r]) and r.on.permits in b.permits and r.on.pin = b.pin } } } for 3
A_R1__without_KindsKnown: check { Assume.on = M1 + M2 + M3 + HashesDiffer + PolicyFloor implies { all r: S3 & Green, b: forkBase[r] + releaseBase[r] | no r.jobCount implies { b.claims in r.on.claims and (all s: (b.claims).Fn | b.words[s] = r.on.words[s] and s in established[r]) and r.on.permits in b.permits and r.on.pin = b.pin } } } for 3
A_R1__without_PolicyFloor: check { Assume.on = M1 + M2 + M3 + HashesDiffer + KindsKnown implies { all r: S3 & Green, b: forkBase[r] + releaseBase[r] | no r.jobCount implies { b.claims in r.on.claims and (all s: (b.claims).Fn | b.words[s] = r.on.words[s] and s in established[r]) and r.on.permits in b.permits and r.on.pin = b.pin } } } for 3
