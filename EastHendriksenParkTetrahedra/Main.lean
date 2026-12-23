/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EastHendriksenParkTetrahedra.Compute
public import EastHendriksenParkTetrahedra.Least
public import EastHendriksenParkTetrahedra.Thin

/-!
# Main theorems

Conjecture 4.13 and formula (4.10) of East, Hendriksen and Park, *On the enumeration of integer
tetrahedra*, with the exact stable range.
-/

@[expose] public section

namespace EastHendriksenParkTetrahedra

/-- Six positive lengths of size at most `D` whose sum exceeds `(4 + α) D` are the edge lengths of
a nondegenerate tetrahedron, in every arrangement. -/
theorem realizable_of_large_edgeSum {D : ℝ} {x : Fin 4 → Fin 4 → ℝ}
    (hsymm : ∀ i j, x i j = x j i) (hpos : ∀ i j, i ≠ j → 0 < x i j)
    (hle : ∀ i j, i ≠ j → x i j ≤ D)
    (hsum : (4 + alpha) * D < x 0 1 + x 0 2 + x 0 3 + x 1 2 + x 1 3 + x 2 3) :
    ∃ p : Fin 4 → E3, AffineIndependent ℝ p ∧ ∀ i j, i ≠ j → dist (p i) (p j) = x i j := by
  obtain ⟨p, hp, h01, h23, h02, h13, h03, h12⟩ := realizable_of_sum
    (hpos 0 1 (by decide)) (hpos 2 3 (by decide)) (hpos 0 2 (by decide)) (hpos 1 3 (by decide))
    (hpos 0 3 (by decide)) (hpos 1 2 (by decide)) (hle 0 1 (by decide)) (hle 2 3 (by decide))
    (hle 0 2 (by decide)) (hle 1 3 (by decide)) (hle 0 3 (by decide)) (hle 1 2 (by decide))
    (by linarith)
  refine ⟨p, hp, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | assumption
      | (rw [dist_comm, hsymm]; assumption)

/-- Four points of a plane with mutual distances at most `D` have distance sum at most
`(4 + α) D`, and this is attained. -/
theorem coplanar_edgeSum_sharp :
    (∀ (p : Fin 4 → E3) (D : ℝ), ¬ AffineIndependent ℝ p → (∀ i j, dist (p i) (p j) ≤ D) →
      edgeSum p ≤ (4 + alpha) * D) ∧
    ∃ p : Fin 4 → E3, ¬ AffineIndependent ℝ p ∧ (∀ i j, dist (p i) (p j) ≤ 1) ∧
      edgeSum p = 4 + alpha :=
  ⟨fun _ _ h hD => coplanar_edgeSum_le h hD, exists_coplanar_edgeSum_eq⟩

theorem count_eq_iff (d k : ℕ) :
    (tetraCount d (6 * d - k) : ℚ) = stableValue k ↔
      tetraCount d (6 * d - k) = deficitOrbits k := by
  rw [← deficitOrbits_eq_stableValue]; exact Nat.cast_inj

/-- The stable value is an upper bound for the count at every edge sum. -/
theorem tetraCount_le_stableValue {d k : ℕ} (hk : k ≤ 6 * d) :
    (tetraCount d (6 * d - k) : ℚ) ≤ stableValue k := by
  rw [← deficitOrbits_eq_stableValue]; exact_mod_cast tetraCount_le hk

/-- **Conjecture 4.13**, for every `d` and every `k < (2 - √6 + √2) d`. -/
theorem conjecture_4_13 {d k : ℕ} (h : (k : ℝ) < (2 - √6 + √2) * d) :
    (tetraCount d (6 * d - k) : ℚ) = stableValue k := by
  have h' : (k : ℝ) < (2 - alpha) * d := by
    rw [show 2 - alpha = 2 - √6 + √2 by unfold alpha; ring]; exact h
  have hk : k ≤ 6 * d := by
    have h1 : (k : ℝ) ≤ (6 * d : ℕ) := by
      have := mul_nonneg alpha_pos.le (Nat.cast_nonneg (α := ℝ) d)
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    exact_mod_cast h1
  rw [count_eq_iff, tetraCount_eq hk]
  unfold deficitOrbits
  have h2 : realDef d k = {e | IsDeficit k e} :=
    Set.Subset.antisymm (realDef_subset d k) fun e he => mem_realDef_of_lt h' he
  rw [h2]; rfl

/-- **The exact stable range.** For `d ≥ 2` and every edge sum `n ≤ 6 d` the count is the stable
value exactly when `n > 4 d + σ(d)`. -/
theorem stable_range_iff {d n : ℕ} (hd : 2 ≤ d) (hn : n ≤ 6 * d) :
    (tetraCount d n : ℚ) = stableValue (6 * d - n) ↔ 4 * d + legMax d < n := by
  have h := stable_iff (k := 6 * d - n) hd (by omega)
  rw [← count_eq_iff, show 6 * d - (6 * d - n) = n by omega] at h
  exact h

/-- `σ(d)` is `⌊α d⌋`, or one less on the exceptional set. -/
theorem legMax_value {d : ℕ} (hd : 2 ≤ d) :
    (d ∉ exceptional → legMax d = ⌊alpha * d⌋₊) ∧
      (d ∈ exceptional → legMax d + 1 = ⌊alpha * d⌋₊) :=
  ⟨legMax_of_notMem hd, legMax_of_mem⟩

/-- "Stable exactly when `n > (4 + √6 - √2) d`" holds for `d` if and only if `d` is not
exceptional. -/
theorem sharp_form_iff {d : ℕ} (hd : 1 ≤ d) :
    (∀ n ≤ 6 * d, ((tetraCount d n : ℚ) = stableValue (6 * d - n) ↔
      (4 + alpha) * d < n)) ↔ d ∉ exceptional := by
  have hα := alpha_bounds
  rcases hd.eq_or_lt with rfl | hd
  · refine iff_of_true (fun n hn => ?_) fun h => ?_
    · obtain rfl | hn := hn.eq_or_lt
      · refine iff_of_true ?_ (by push_cast; linarith)
        exact conjecture_4_13 (d := 1) (k := 0) (by
          rw [show 2 - √6 + √2 = 2 - alpha by unfold alpha; ring]; push_cast; linarith)
      · refine iff_of_false (fun h => ?_) (fun h => ?_)
        · have h1 := (count_eq_iff 1 (6 * 1 - n)).1
            (by rw [show 6 * 1 - (6 * 1 - n) = n by omega]; exact h)
          rw [tetraCount_eq_iff (by omega)] at h1
          obtain ⟨e, he, he'⟩ := exists_notMem_single (d := 1) (k := 6 * 1 - n) (by omega)
          exact he' (h1 e he)
        · have : (n : ℝ) ≤ 5 := by exact_mod_cast (by omega : n ≤ 5)
          push_cast at h; linarith
    · obtain ⟨m, hm, h'⟩ := exceptional_iff.1 h
      have := (exceptional_facts hm h').1
      omega
  · have hd0 : (0 : ℝ) ≤ alpha * d := mul_nonneg alpha_pos.le (Nat.cast_nonneg _)
    have hfl : ∀ n : ℕ, (4 + alpha) * (d : ℝ) < n ↔ 4 * d + ⌊alpha * d⌋₊ < n := by
      intro n
      constructor
      · intro h
        have h1 := Nat.floor_le hd0
        have : ((4 * d + ⌊alpha * d⌋₊ : ℕ) : ℝ) < n := by push_cast; linarith
        exact_mod_cast this
      · intro h
        have h1 := Nat.lt_floor_add_one (alpha * d)
        have : ((4 * d + ⌊alpha * d⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h
        push_cast at this; linarith
    constructor
    · intro h hE
      have h1 := legMax_of_mem hE
      have h2 : ⌊alpha * d⌋₊ ≤ 2 * d := by
        have : ((⌊alpha * d⌋₊ : ℕ) : ℝ) ≤ (2 * d : ℕ) := by
          have := Nat.floor_le hd0
          have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg _
          push_cast; nlinarith
        exact_mod_cast this
      have h3 := h (4 * d + ⌊alpha * d⌋₊) (by omega)
      rw [stable_range_iff hd (by omega), hfl] at h3
      omega
    · intro hE n hn
      rw [stable_range_iff hd hn, hfl, legMax_of_notMem hd hE]

/-- For every exceptional `d` the edge sum `4 d + ⌊α d⌋` does not exceed `(4 + √6 - √2) d`, yet
its count is the stable value. -/
theorem exceptional_stable {d : ℕ} (h : d ∈ exceptional) :
    (tetraCount d (4 * d + ⌊alpha * d⌋₊) : ℚ) = stableValue (6 * d - (4 * d + ⌊alpha * d⌋₊)) ∧
      ((4 * d + ⌊alpha * d⌋₊ : ℕ) : ℝ) ≤ (4 + alpha) * d := by
  obtain ⟨m, hm, h'⟩ := exceptional_iff.1 h
  have h29 := (exceptional_facts hm h').1
  have h1 := legMax_of_mem h
  have h0 := Nat.floor_le (mul_nonneg alpha_pos.le (Nat.cast_nonneg (α := ℝ) d))
  have h2 : ⌊alpha * d⌋₊ ≤ 2 * d := by
    have : ((⌊alpha * d⌋₊ : ℕ) : ℝ) ≤ (2 * d : ℕ) := by
      have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      push_cast; nlinarith [alpha_bounds.2]
    exact_mod_cast this
  refine ⟨(stable_range_iff (by omega) (by omega)).2 (by omega), ?_⟩
  push_cast; linarith

/-- The count agrees with the stable value on all of `0 ≤ k < d`, the approximate range printed with
the conjecture, exactly when `d ≤ 28`. -/
theorem printed_range_iff {d : ℕ} (hd : 1 ≤ d) :
    (∀ k < d, (tetraCount d (6 * d - k) : ℚ) = stableValue k) ↔ d ≤ 28 := by
  obtain ⟨a1, a2⟩ := alpha_bounds
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have h1 := (count_eq_iff d (d - 1)).1 (h (d - 1) (by omega))
    rw [stable_iff (by omega) (by omega)] at h1
    have hd' : (29 : ℝ) ≤ d := by exact_mod_cast hn
    have h2 : d + 1 ≤ ⌊alpha * d⌋₊ := by
      apply Nat.le_floor; push_cast; nlinarith
    by_cases hE : d ∈ exceptional
    · have h3 := legMax_of_mem hE
      obtain ⟨m, hm, h'⟩ := exceptional_iff.1 hE
      have h4 := (exceptional_facts hm h').2.2
      have h5 : d + 1 = 2 * m + 1 := by omega
      have h6 : (d : ℝ) + 1 = 2 * m + 1 := by exact_mod_cast h5
      rw [← h6] at h4
      nlinarith
    · have h3 := legMax_of_notMem (by omega) hE
      omega
  · intro h k hk
    apply conjecture_4_13
    rw [show 2 - √6 + √2 = 2 - alpha by unfold alpha; ring]
    have h1 : (k : ℝ) + 1 ≤ d := by exact_mod_cast hk
    have h2 : (d : ℝ) ≤ 28 := by exact_mod_cast h
    nlinarith

/-- At `d = 29` and `k = 28` there are `6744` tetrahedra, against the stable value `6747`. -/
theorem printed_range_failure : tetraCount 29 (6 * 29 - 28) = 6744 ∧ stableValue 28 = 6747 :=
  ⟨tetraCount_29_146, by norm_num [stableValue, bTerm]⟩

/-- **Formula (4.10)**: `2 d + 15` tetrahedra with longest edge `d` and edge sum `3 d + 5`, for
every `d ≥ 1111`. -/
theorem formula_4_10 {d : ℕ} (hd : 1111 ≤ d) : tetraCount d (3 * d + 5) = 2 * d + 15 :=
  tetraCount_thin hd

/-- The threshold `1111` in formula (4.10) is optimal: at `d = 1110` the count is `2236`, not
`2235`. -/
theorem formula_4_10_threshold : tetraCount 1110 (3 * 1110 + 5) = 2236 :=
  tetraCount_thin_1110

end EastHendriksenParkTetrahedra
