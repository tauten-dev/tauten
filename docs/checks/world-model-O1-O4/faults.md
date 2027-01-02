# The faults, in three tools and under two sets of assumptions

Part of the [trial check](../world-model-O1-O4.md). Question of each row: is there a green that does not mention it? `Faults.als`, scope 3; every "no" was also run at scope 4.
"M": under the charter's M1 to M3 only. "All": under every assumption named in `TautenWorld.als` and `Architecture.als`, except that no world can be tied. 2.x is under all.

| Fault: is there a green that does not mention it? (`Faults.als`) | 2.x | charter's tool, M / all | 3.0, M / all |
|---|---|---|---|
| #334 no claim; only marker-free decisions | yes | yes / no | yes / **yes**, where no function owes a law; else no |
| #301 a law that no function of the product it names is tied to | yes | yes / no | yes / **yes** for a plain function; else no |
| #372 the issue's world | yes | yes / **yes** once a world can be tied | yes / **yes**; for a decision no |
| #373 a decision that always refuses | yes | yes / no | yes / no |
| #376 a lock recorded again (3.0: the persisted shape) | yes | yes / no | yes / no |
| a list read in two ways | yes | yes / no | yes / no |
| a check cut, in a product or in tauten | yes | yes / no | yes / **yes** |
| #376 spread over two changes: the lock recorded again on an earlier branch, and a release whose list is silent | yes | yes / no | yes / no |
| a dropped marker | yes | yes / no | no / no (there is none) |
| **a dropped fix without a test** | yes | yes / **yes** | yes / **yes** |
| a lowered pin | yes | yes / **yes**, lowered to 2.x | yes / no; but the green is the other tool's |
| a forged result, on the server; of a release | yes | yes / no | no / no |
| a forged result, read on the author's machine | yes | yes / no | yes / no (`PrintedByTool`) |

In 3.0 every defect of the list that can exist there is reachable in a run (`*__3_there`), so a "no" is not an empty one.

## Which option excludes which fault, whatever the tool
A check per fault and option (`<fault>__<option>`): no green of any tool that meets the objective in that option has the fault unmentioned.

| Objective | Excludes |
|---|---|
| O1 green, D2 b or c, either reading | #334 |
| O1 strength | a forged result, and a release on it; wide: #301 too |
| O1 left out is printed, D3 b, wide | #334, the dropped marker |
| O2 with D4 b or c | the list read in two ways; wide: #301 too |
| O3 with D5 a or b, D6 c in the reading with subjects | #376, the cut checks, the marker, the pin |
| O3, D6 a / b / c, without subjects | the pin / a product's cut check and the pin / both cut checks and the pin |
| O3, D6 a / b, with subjects | #376, the marker and the pin; b: a product's cut check too |
| none | **#372 as the issue has it, #373, #376 spread over two changes, the dropped fix** |

Each option was asked alone. #373 stays under D2 (c) because a function may be waived and O1's sentence on "green" does not say that the waiver is seen; that is D3's sentence, and the two together were not run. The lock spread over two changes stays because D5 was asked here for runs, and it is the release's list that is silent. The charter's tool and 3.0 exclude both by what they do.
