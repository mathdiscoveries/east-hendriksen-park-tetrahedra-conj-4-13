/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.MetricSpace.Congruence

/-!
# Integer tetrahedra: statements

The definitions of the library and the compared theorems, stated without proof.
-/

@[expose] public section

namespace EastHendriksenParkTetrahedra

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The sum of the six edge lengths of a labelled quadruple of points. -/
noncomputable def edgeSum (p : Fin 4 → E3) : ℝ :=
  dist (p 0) (p 1) + dist (p 0) (p 2) + dist (p 0) (p 3)
    + dist (p 1) (p 2) + dist (p 1) (p 3) + dist (p 2) (p 3)

/-- `p` lists the vertices of a nondegenerate tetrahedron whose six edge
lengths are integers, whose longest edge is `d`, and whose edge lengths add up
to `n`. -/
structure IsIntegerTetrahedron (d n : ℕ) (p : Fin 4 → E3) : Prop where
  /-- The four vertices do not lie in a common plane. -/
  nondegenerate : AffineIndependent ℝ p
  /-- Every edge length is an integer. -/
  integral : ∀ i j, ∃ m : ℕ, dist (p i) (p j) = m
  /-- No edge is longer than `d`. -/
  dist_le : ∀ i j, dist (p i) (p j) ≤ d
  /-- Some edge has length `d`. -/
  attained : ∃ i j, dist (p i) (p j) = d
  /-- The six edge lengths add up to `n`. -/
  edgeSum_eq : edgeSum p = n

/-- Two labelled quadruples describe the same tetrahedron up to congruence:
after relabelling the vertices all pairwise distances agree. -/
def SameShape (p q : Fin 4 → E3) : Prop :=
  ∃ σ : Equiv.Perm (Fin 4), Congruent p (q ∘ σ)

/-- The number `^d t_n` of nondegenerate integer tetrahedra, up to congruence,
with longest edge `d` and edge sum `n`. -/
noncomputable def tetraCount (d n : ℕ) : ℕ :=
  Nat.card (Quot fun p q : {p : Fin 4 → E3 // IsIntegerTetrahedron d n p} =>
    SameShape p.1 q.1)

/-- The correction term `b_k` of formula (4.12). -/
def bTerm (k : ℕ) : ℚ :=
  if k = 0 then 96
  else if k % 12 = 0 then 192
  else if k % 12 = 1 ∨ k % 12 = 5 ∨ k % 12 = 7 ∨ k % 12 = 11 then 53
  else if k % 12 = 2 ∨ k % 12 = 10 then 104
  else if k % 12 = 3 ∨ k % 12 = 9 then 117
  else if k % 12 = 4 ∨ k % 12 = 8 then 128
  else 168

/-- The printed stable value `a_k = (k⁴ + 42 k² + b_k) / 96` of formula (4.12). -/
def stableValue (k : ℕ) : ℚ := ((k : ℚ) ^ 4 + 42 * (k : ℚ) ^ 2 + bTerm k) / 96

/-- The constant `α = √6 - √2 = 4 sin (π / 12)`. -/
noncomputable def alpha : ℝ := √6 - √2

/-- A labelling `e` of the six edges of a tetrahedron by natural numbers with
sum `k`, at least one of them zero. These are the deficits `d - length`. -/
structure IsDeficit (k : ℕ) (e : Fin 4 → Fin 4 → ℕ) : Prop where
  /-- The label does not depend on the orientation of the edge. -/
  symm : ∀ i j, e i j = e j i
  /-- Convention on the diagonal. -/
  diag : ∀ i, e i i = 0
  /-- The six labels add up to `k`. -/
  sum_eq : e 0 1 + e 0 2 + e 0 3 + e 1 2 + e 1 3 + e 2 3 = k
  /-- Some edge has label zero. -/
  exists_zero : ∃ i j, i ≠ j ∧ e i j = 0

/-- The number of deficit labellings with sum `k` up to relabelling the four
vertices. -/
noncomputable def deficitOrbits (k : ℕ) : ℕ :=
  Nat.card (Quot fun e f : {e : Fin 4 → Fin 4 → ℕ // IsDeficit k e} =>
    ∃ σ : Equiv.Perm (Fin 4), ∀ i j, e.1 i j = f.1 (σ i) (σ j))

open Classical in
/-- `σ(d)` is the largest sum `x + y` of integers `1 ≤ x, y ≤ d` with
`arcsin (x / 2d) + arcsin (y / 2d) ≤ π / 6`, or zero if there is no such pair. -/
noncomputable def legMax (d : ℕ) : ℕ :=
  ((Finset.Icc 1 d ×ˢ Finset.Icc 1 d).filter fun z : ℕ × ℕ =>
    Real.arcsin ((z.1 : ℝ) / (2 * d)) + Real.arcsin ((z.2 : ℝ) / (2 * d))
      ≤ Real.pi / 6).sup fun z => z.1 + z.2

/-- The exceptional set `E`: with `q = ⌊α d⌋` odd and `m = (q - 1) / 2`,
`arcsin (m / 2d) + arcsin ((m + 1) / 2d) > π / 6`. -/
def exceptional : Set ℕ :=
  {d | ∃ m : ℕ, ⌊alpha * d⌋₊ = 2 * m + 1 ∧
    Real.pi / 6 < Real.arcsin ((m : ℝ) / (2 * d))
      + Real.arcsin (((m : ℝ) + 1) / (2 * d))}

/-- The integer `d*`, the smallest element of `E`. -/
def dStar : ℕ := 12386952821778676874628937202524952006243

/-- **Conjecture 4.13**, for every `d` and every `k < (2 - √6 + √2) d`. -/
theorem conjecture_4_13 {d k : ℕ} (h : (k : ℝ) < (2 - √6 + √2) * d) :
    (tetraCount d (6 * d - k) : ℚ) = stableValue k := by
  sorry

/-- **The exact stable range.** For `d ≥ 2` and every edge sum `n ≤ 6 d` the count is the stable
value exactly when `n > 4 d + σ(d)`. -/
theorem stable_range_iff {d n : ℕ} (hd : 2 ≤ d) (hn : n ≤ 6 * d) :
    (tetraCount d n : ℚ) = stableValue (6 * d - n) ↔ 4 * d + legMax d < n := by
  sorry

/-- `σ(d)` is `⌊α d⌋`, or one less on the exceptional set. -/
theorem legMax_value {d : ℕ} (hd : 2 ≤ d) :
    (d ∉ exceptional → legMax d = ⌊alpha * d⌋₊) ∧
      (d ∈ exceptional → legMax d + 1 = ⌊alpha * d⌋₊) := by
  sorry

/-- "Stable exactly when `n > (4 + √6 - √2) d`" holds for `d` if and only if `d` is not
exceptional. -/
theorem sharp_form_iff {d : ℕ} (hd : 1 ≤ d) :
    (∀ n ≤ 6 * d, ((tetraCount d n : ℚ) = stableValue (6 * d - n) ↔
      (4 + alpha) * d < n)) ↔ d ∉ exceptional := by
  sorry

/-- `d*` is the smallest exceptional longest edge. -/
theorem isLeast_exceptional : IsLeast exceptional dStar := by
  sorry

/-- For every exceptional `d` the edge sum `4 d + ⌊α d⌋` does not exceed `(4 + √6 - √2) d`, yet
its count is the stable value. -/
theorem exceptional_stable {d : ℕ} (h : d ∈ exceptional) :
    (tetraCount d (4 * d + ⌊alpha * d⌋₊) : ℚ) = stableValue (6 * d - (4 * d + ⌊alpha * d⌋₊)) ∧
      ((4 * d + ⌊alpha * d⌋₊ : ℕ) : ℝ) ≤ (4 + alpha) * d := by
  sorry

/-- The count agrees with the stable value on all of `0 ≤ k < d`, the approximate range printed with
the conjecture, exactly when `d ≤ 28`. -/
theorem printed_range_iff {d : ℕ} (hd : 1 ≤ d) :
    (∀ k < d, (tetraCount d (6 * d - k) : ℚ) = stableValue k) ↔ d ≤ 28 := by
  sorry

/-- At `d = 29` and `k = 28` there are `6744` tetrahedra, against the stable value `6747`. -/
theorem printed_range_failure : tetraCount 29 (6 * 29 - 28) = 6744 ∧ stableValue 28 = 6747 := by
  sorry

/-- The stable value is an upper bound for the count at every edge sum. -/
theorem tetraCount_le_stableValue {d k : ℕ} (hk : k ≤ 6 * d) :
    (tetraCount d (6 * d - k) : ℚ) ≤ stableValue k := by
  sorry

/-- The number of deficit orbits equals the printed stable value, which is `1` at zero and
quasi-polynomial for positive `k`. -/
theorem deficitOrbits_eq_stableValue (k : ℕ) : (deficitOrbits k : ℚ) = stableValue k := by
  sorry

/-- Six positive lengths of size at most `D` whose sum exceeds `(4 + α) D` are the edge lengths of
a nondegenerate tetrahedron, in every arrangement. -/
theorem realizable_of_large_edgeSum {D : ℝ} {x : Fin 4 → Fin 4 → ℝ}
    (hsymm : ∀ i j, x i j = x j i) (hpos : ∀ i j, i ≠ j → 0 < x i j)
    (hle : ∀ i j, i ≠ j → x i j ≤ D)
    (hsum : (4 + alpha) * D < x 0 1 + x 0 2 + x 0 3 + x 1 2 + x 1 3 + x 2 3) :
    ∃ p : Fin 4 → E3, AffineIndependent ℝ p ∧ ∀ i j, i ≠ j → dist (p i) (p j) = x i j := by
  sorry

/-- Four points of a plane with mutual distances at most `D` have distance sum at most
`(4 + α) D`, and this is attained. -/
theorem coplanar_edgeSum_sharp :
    (∀ (p : Fin 4 → E3) (D : ℝ), ¬ AffineIndependent ℝ p → (∀ i j, dist (p i) (p j) ≤ D) →
      edgeSum p ≤ (4 + alpha) * D) ∧
    ∃ p : Fin 4 → E3, ¬ AffineIndependent ℝ p ∧ (∀ i j, dist (p i) (p j) ≤ 1) ∧
      edgeSum p = 4 + alpha := by
  sorry

/-- **Formula (4.10)**: `2 d + 15` tetrahedra with longest edge `d` and edge sum `3 d + 5`, for
every `d ≥ 1111`. -/
theorem formula_4_10 {d : ℕ} (hd : 1111 ≤ d) : tetraCount d (3 * d + 5) = 2 * d + 15 := by
  sorry

/-- The threshold `1111` in formula (4.10) is optimal: at `d = 1110` the count is `2236`, not
`2235`. -/
theorem formula_4_10_threshold : tetraCount 1110 (3 * 1110 + 5) = 2236 := by
  sorry

end EastHendriksenParkTetrahedra
