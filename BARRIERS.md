# Formalization Status

**Remaining barriers: 0 of 14 compared theorems. External hypotheses: 0.**

All 14 compared theorems of `Challenge.lean` are proved in Lean 4 with no `sorry` outside
`Challenge.lean`, no `native_decide` and no hypotheses beyond those in their statements. The axioms are
`propext`, `Classical.choice` and `Quot.sound`.

| # | Compared theorem | Status | Module |
|---|---|---|---|
| 1 | `conjecture_4_13` | proved | `Main` |
| 2 | `stable_range_iff` | proved | `Main` |
| 3 | `legMax_value` | proved | `Main` |
| 4 | `sharp_form_iff` | proved | `Main` |
| 5 | `isLeast_exceptional` | proved | `Least` |
| 6 | `exceptional_stable` | proved | `Main` |
| 7 | `printed_range_iff` | proved | `Main` |
| 8 | `printed_range_failure` | proved | `Main` |
| 9 | `tetraCount_le_stableValue` | proved | `Main` |
| 10 | `deficitOrbits_eq_stableValue` | proved | `Burnside` |
| 11 | `realizable_of_large_edgeSum` | proved | `Main` |
| 12 | `coplanar_edgeSum_sharp` | proved | `Main` |
| 13 | `formula_4_10` | proved | `Main` |
| 14 | `formula_4_10_threshold` | proved | `Main` |

The Lean kernel checks the count at longest edge 29 and edge sum 146, the thin labellings at edge sum
3d + 5 and the arithmetic tests on 31 supplied fractions used to exclude exceptional d below d*.

## Not formalized

The count at edge sum 3d + k for general k, the limit in Conjecture 4.1 of the source paper, the exact
shortfall at the edge sum 4d + ⌊αd⌋ and the numerical tables are not stated here. They are outside the
scope of the compared theorems.
