# alloy-referee: TautenWorld.als

Phases done: base, no-facts, selfcheck, core-paragraphs, kill-matrix, core, redundancy, semantic, done. Clauses: 138. Findings: 67. Inconclusive: 0. Self-check: ok.

## Asserts

| check | base | no facts | core (clauses) | transition in core | restating | implied back | critical | flags |
|---|---|---|---|---|---|---|---|---|
| Green_Honest | UNSAT | SAT | 15 | 0 | 1 | 0/10 | 17 | core-partly-restates-assert: 1 of 15 clauses, shared-vocabulary |
| Strength_Honest | UNSAT | SAT | 11 | 0 | 0 | 0/8 | 15 | shared-vocabulary |
| Aside_Printed | UNSAT | SAT | 7 | 0 | 1 | 0/5 | 9 | core-partly-restates-assert: 1 of 7 clauses |
| One_Source | UNSAT | SAT | 15 | 0 | 0 | 0/9 | 17 | shared-vocabulary |
| Loosening_Counted | UNSAT | SAT | 4 | 0 | 0 | 0/4 | 9 | shared-vocabulary |
| Loosening_Listed | UNSAT | SAT | 6 | 0 | 0 | 0/6 | 11 | shared-vocabulary |

## Dead clauses

Neither deleting nor falsifying the clause flips an assert.

- `Shapes#1` L119: `c . decides + c . meant + c . marked in c . fns`
- `Shapes#2` L120: `c . accepts in c . decides`
- `Shapes#3` L121: `c . dep [ Stmt ] in c . fns`
- `Shapes#5` L123: `( c . claims ) . Fn in ( c . way ) . Strength`
- `Shapes#6` L124: `( c . tiedBy ) . Check . kind in HandList + WorldText + Translation`
- `Shapes#7` L125: `c . tiedBy [ Derived ] in ( c . checks ) . Text`
- `History#1` L129: `no c : Commit | c in c . ^ prior or c in c . ^ shownPrior`
- `History#2` L131: `c . fork in c . ^ prior`
- `History#3` L132: `c . shownFork in c . ^ shownPrior`
- `History#4` L133: `some c . prior implies some c . fork`
- `History#5` L134: `some c . prior implies ( c in TautenCommit iff c . prior in TautenCommit )`
- `History#6` L135: `some c . shownPrior implies ( c in TautenCommit iff c . shownPrior in TautenCommit )`
- `History#7` L137: `no r : Release | r in r . ^ last`
- `History#8` L139: `r . last . commit in r . commit . ^ prior`
- `History#9` L140: `r . last = lastRelease [ r . commit ]`
- `History#10` L142: `all disj a , b : Release | a . commit != b . commit`
- `Running#1` L146: `r . on not in TautenCommit implies r . tool = r . on . pin`
- `Running#2` L147: `r . accepted in r . ran`
- `Running#4` L149: `r . same in r . remade`
- `A_M3#1` L171: `all r : Bot | r . named = r . on`
- `A_History#1` L175: `shownPrior = prior`
- `A_Worlds#1` L176-178: `WorldsNotTied in Assume . on implies { no d : Run . remade + Commit . tiedBy . Check | d . kind = WorldText }`
- `Actors#1` L184: `no c : Commit | c . by = Owner`
- `Actors#2` L186: `c . pin . mode = Inventoried`
- `Actors#3` L187: `some c . prior`
- `Actors#4` L188: `sameHand [ c , c . prior ]`
- `Actors#5` L189: `sameSource [ c , c . prior ]`
- `Actors#6` L192: `some c . prior`
- `Actors#7` L192: `sameHand [ c , c . prior ]`
- `sameHand#1` L195: `c . marked = b . marked`
- `sameHand#2` L195: `c . permits = b . permits`
- `sameHand#3` L195: `c . lock = b . lock`
- `sameHand#4` L195: `c . checks = b . checks`
- `sameHand#5` L196: `c . pin = b . pin`
- `sameHand#6` L196: `c . scriptSays = b . scriptSays`
- `sameHand#7` L196: `( c in ScriptOk iff b in ScriptOk )`
- `sameSource#1` L199: `c . fns = b . fns`
- `sameSource#2` L199: `c . decides = b . decides`
- `sameSource#3` L199: `c . accepts = b . accepts`
- `sameSource#4` L199: `c . shape = b . shape`
- `sameSource#5` L200: `c . claims = b . claims`
- `sameSource#6` L200: `c . dep = b . dep`
- `sameSource#7` L200: `c . valid = b . valid`
- `sameSource#8` L200: `c . reads = b . reads`
- `sameSource#9` L201: `c . agrees = b . agrees`
- `sameSource#10` L201: `c . restsOn = b . restsOn`
- `sameSource#11` L201: `c . fixes = b . fixes`
- `OwnerReleases#1` L205: `l . evidence in Green`
- `OwnerReleases#2` L206: `some l . evidence . record implies l . evidence . record = l . commit`
- `ToolInventoried#1` L319: `r in Green iff ( r . on in ScriptOk and r . on . lock = r . seenShape )`
- `ToolInventoried#2` L320: `r . says = r . on . scriptSays`
- `ToolInventoried#3` L321: `no r . aside`
- `ToolInventoried#4` L322: `no r . counted`
- `ToolInventoried#5` L323: `no r . record`
- `seenAnswered#2` L337: `( Built . rd = Wide implies f in r . seenDep [ s ] )` (redundant: in the core of Aside_Printed; deletable alone, not together with `restTied#2`) (redundant: in the core of Green_Honest; deletable alone, not together with `restTied#2`, `greenByD4#2`, `greenByD4#3`)
- `greenByD2#1` L340: `Built . d2 = D2a implies ( r . on . claims ) . Fn in r . accepted`
- `greenByD2#3` L343: `f in r . seenFns` (redundant: in the core of Green_Honest; deletable alone, not together with `Shapes#3`, `greenByD4#2`, `greenByD4#3`)
- `greenByD4#2` L351: `r . on . claims [ Stmt ] in r . seenFns` (redundant: in the core of One_Source; deletable alone, not together with `Shapes#1`, `Shapes#2`, `Shapes#3`, `Shapes#4`, `Shapes#5`, `Shapes#6`, `Shapes#7`, `greenByD2#2`, `greenByD2#3`, `greenByD2#4`)
- `ToolProposed#6` L363: `r . record = ( Built . d3 = D3c => r . named else none )`

## Inert assert-side clauses

Only asserts use the predicate, and neither deleting nor falsifying the clause changes them.

- `Recommended#3` L371: `Built . d3 = D3b`

## Unused predicate clauses

- `O1#1` L279: `O1_Green [ a , w ]`
- `O1#2` L279: `O1_Strength [ w ]`
- `O1#3` L279: `O1_Aside [ b , w ]`
- `O3#1` L309: `O3_Run [ a , b , l ]`
- `O3#2` L309: `O3_Release [ a , b , l ]`
- `O3_Exact#1` L311: `all r : Run , x : r . on . prior | r . counted = loosened [ x , r . on ]`
- `O4#1` L314: `all r : Run | # r . ran <= n`

## Run-only clauses

- `HonestGreen#1` L400: `r . tool . mode = Proposed`
- `HonestGreen#2` L401: `some r . on . permits`
- `HonestGreen#3` L401: `some r . on . decides & r . on . marked`
- `HonestGreen#4` L402: `r . says [ s ] = Proved`
- `HonestGreen#5` L402: `some r . on . restsOn [ s ]`
- `HonestGreen#6` L403: `some r . on . reads`
- `HonestGreen#7` L403: `some r . counted`

## Cores

The clauses the assert was found to need. The size counts them without wrappers, each clause being the smallest piece the tool deletes, not a top-level formula.

- **Green_Honest**: `Shapes#4`, `Running#3`, `A_M1#1`, `A_M1#2`, `A_M1#3`, `A_M2#1`, `A_Dependence#1`, `seenAnswered#1` (verbatim), `seenAnswered#2`, `greenByD2#2`, `greenByD2#3`, `greenByD2#4` (wrapper), `greenByD2#5`, `ToolProposed#1`, `ToolProposed#2`, `ToolProposed#3`
- **Strength_Honest**: `Running#5`, `Running#6`, `A_M1#4`, `A_M2#1`, `A_M2#2`, `A_Dependence#1`, `seenTied#1`, `restTied#1`, `restTied#2`, `ToolProposed#1`, `ToolProposed#3`
- **Aside_Printed**: `A_M1#1`, `A_M2#1`, `A_Dependence#1`, `seenAnswered#1` (verbatim), `seenAnswered#2`, `ToolProposed#1`, `ToolProposed#4`
- **One_Source**: `Running#5`, `Running#6`, `A_M1#1`, `A_M1#4`, `A_M2#2`, `A_Dependence#1`, `seenTied#1`, `restTied#1`, `restTied#2`, `greenByD4#1`, `greenByD4#2`, `greenByD4#3`, `ToolProposed#1`, `ToolProposed#2`, `ToolProposed#3`
- **Loosening_Counted**: `A_M3#2`, `A_Bot#1`, `A_History#2`, `ToolProposed#5`
- **Loosening_Listed**: `A_M3#2`, `A_M3#3`, `A_Bot#1`, `A_History#2`, `ToolProposed#5`, `ReleaseList#1`

## No-facts diagnostic

No assert holds with every fact removed.

## Commands

- check `Green_Honest` L391: UNSAT
- check `Strength_Honest` L392: UNSAT
- check `Aside_Printed` L393: UNSAT
- check `One_Source` L394: UNSAT
- check `Loosening_Counted` L395: UNSAT
- check `Loosening_Listed` L396: UNSAT
- run `Green_Reachable` L405: SAT
- run `Release_Reachable` L407: SAT
