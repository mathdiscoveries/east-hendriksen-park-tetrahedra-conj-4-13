/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EastHendriksenParkTetrahedra

/-!
# Checks on the definitions

The tests include small examples and counterexamples for the definitions. The positive membership
test for the exceptional set uses its least element `d*`.
-/

@[expose] public section

namespace EastHendriksenParkTetrahedra.Sanity

theorem edgeSum_const (x : E3) : edgeSum (fun _ => x) = 0 := by simp [edgeSum]

/-- The regular tetrahedron with unit edges is an integer tetrahedron. -/
theorem exists_unit : ∃ p, IsIntegerTetrahedron 1 6 p := by
  have h := alpha_bounds
  obtain ⟨p, hp, hd⟩ := realizable_of_large_edgeSum (D := 1) (x := fun _ _ => 1)
    (fun _ _ => rfl) (fun _ _ _ => one_pos) (fun _ _ _ => le_rfl) (by linarith)
  have hd' : ∀ i j, dist (p i) (p j) = if i = j then 0 else 1 := by
    intro i j
    split_ifs with hij
    · rw [hij, dist_self]
    · exact hd i j hij
  refine ⟨p, hp, fun i j => ?_, fun i j => ?_, ⟨0, 1, by simp [hd']⟩, ?_⟩
  · rw [hd']; split_ifs
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  · rw [hd']; split_ifs <;> simp
  · simp only [edgeSum, hd']; norm_num [Fin.ext_iff]

/-- A constant quadruple is never an integer tetrahedron. -/
theorem not_isIntegerTetrahedron_const (d n : ℕ) (x : E3) :
    ¬ IsIntegerTetrahedron d n (fun _ => x) := fun h => by
  have h' : (0 : Fin 4) = 1 := h.nondegenerate.injective rfl
  exact absurd h' (by decide)

/-- The edges of an integer tetrahedron are at least one, so the edge sum is at least six. -/
theorem six_le_of_isIntegerTetrahedron {d n : ℕ} {p : Fin 4 → E3}
    (h : IsIntegerTetrahedron d n p) : 6 ≤ n := by
  have key : ∀ i j, i ≠ j → (1 : ℝ) ≤ dist (p i) (p j) := by
    intro i j hij
    obtain ⟨m, hm⟩ := h.integral i j
    have h0 : 0 < dist (p i) (p j) := dist_pos.2 fun e => hij (h.nondegenerate.injective e)
    rw [hm] at h0 ⊢
    exact_mod_cast h0
  have hs := h.edgeSum_eq
  unfold edgeSum at hs
  have h1 := key 0 1 (by decide)
  have h2 := key 0 2 (by decide)
  have h3 := key 0 3 (by decide)
  have h4 := key 1 2 (by decide)
  have h5 := key 1 3 (by decide)
  have h6 := key 2 3 (by decide)
  have : (6 : ℝ) ≤ n := by linarith
  exact_mod_cast this

/-- `SameShape` is an equivalence relation, so the quotient counts its classes. -/
theorem sameShape_equivalence : Equivalence SameShape := by
  refine ⟨fun p => ⟨1, fun i j => by simp⟩, ?_, ?_⟩
  · rintro p q ⟨σ, h⟩
    refine ⟨σ⁻¹, fun i j => ?_⟩
    have := h (σ⁻¹ i) (σ⁻¹ j)
    simpa using this.symm
  · rintro p q r ⟨σ, h⟩ ⟨τ, h'⟩
    refine ⟨τ * σ, fun i j => ?_⟩
    have := h' (σ i) (σ j)
    simpa using (h i j).trans this

/-- A tetrahedron does not have the same shape as four coincident points. -/
theorem not_sameShape_const {p : Fin 4 → E3} (hp : AffineIndependent ℝ p) (x : E3) :
    ¬ SameShape p (fun _ => x) := by
  rintro ⟨σ, h⟩
  have h1 := h.dist_eq 0 1
  simp only [Function.comp_apply, dist_self] at h1
  exact absurd (hp.injective (dist_eq_zero.1 h1)) (by decide)

theorem bTerm_values : bTerm 0 = 96 ∧ bTerm 12 = 192 ∧ bTerm 1 = 53 ∧ bTerm 2 = 104 ∧
    bTerm 3 = 117 ∧ bTerm 4 = 128 ∧ bTerm 6 = 168 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [bTerm]

theorem bTerm_twelve_ne_zero_case : bTerm 12 ≠ bTerm 0 := by norm_num [bTerm]

/-- The first entries of the stable sequence in the paper. -/
theorem stableValue_values : (List.range 13).map stableValue =
    [1, 1, 3, 6, 11, 18, 31, 47, 72, 105, 149, 206, 281] := by
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil]
  norm_num [stableValue, bTerm]

theorem stableValue_ne : stableValue 3 ≠ 5 := by norm_num [stableValue, bTerm]

private theorem small {k : ℕ} (hk : k = 0 ∨ k = 1) : stableValue k = 1 := by
  rcases hk with rfl | rfl <;> norm_num [stableValue, bTerm]

/-- There is one tetrahedron with longest edge `1` and edge sum `6`. -/
theorem tetraCount_one_six : tetraCount 1 6 = 1 := by
  have h := conjecture_4_13 (d := 1) (k := 0) (by
    have := alpha_bounds; unfold alpha at this; push_cast; linarith)
  rw [small (Or.inl rfl)] at h
  exact_mod_cast h

/-- There is one tetrahedron with edges `2, 2, 2, 2, 2, 1`. -/
theorem tetraCount_two_eleven : tetraCount 2 11 = 1 := by
  have h := conjecture_4_13 (d := 2) (k := 1) (by
    have := alpha_bounds; unfold alpha at this; push_cast; linarith)
  rw [small (Or.inr rfl)] at h
  exact_mod_cast h

theorem tetraCount_eq_zero {d n : ℕ} (hn : n < 6) : tetraCount d n = 0 := by
  have : IsEmpty {p : Fin 4 → E3 // IsIntegerTetrahedron d n p} :=
    ⟨fun p => absurd (six_le_of_isIntegerTetrahedron p.2) (by omega)⟩
  unfold tetraCount
  have : IsEmpty (Quot fun p q : {p : Fin 4 → E3 // IsIntegerTetrahedron d n p} =>
    SameShape p.1 q.1) := ⟨fun z => z.exists_rep.elim fun p _ => this.false p⟩
  exact Nat.card_of_isEmpty

theorem alpha_eq : alpha = 4 * Real.sin (Real.pi / 12) := alpha_eq_sin

theorem alpha_near : 1.0352 < alpha ∧ alpha < 1.0353 := by
  have := alpha_bounds
  constructor <;> linarith

theorem alpha_ne_one : alpha ≠ 1 := by
  have := alpha_near.1
  intro h
  norm_num [h] at this

theorem isDeficit_zero : IsDeficit 0 (fun _ _ => 0) :=
  ⟨fun _ _ => rfl, fun _ => rfl, rfl, 0, 1, by decide, rfl⟩

/-- Six positive labels are not a deficit labelling. -/
theorem not_isDeficit_ones : ¬ IsDeficit 6 (fun i j => if i = j then 0 else 1) := fun h => by
  obtain ⟨i, j, hij, h0⟩ := h.exists_zero
  simp [hij] at h0

theorem deficitOrbits_values : deficitOrbits 1 = 1 ∧ deficitOrbits 2 = 3 ∧ deficitOrbits 6 = 31 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · have h := deficitOrbits_eq_stableValue
    first
      | (have h1 := h 1; norm_num [stableValue, bTerm] at h1; exact_mod_cast h1)
      | (have h1 := h 2; norm_num [stableValue, bTerm] at h1; exact_mod_cast h1)
      | (have h1 := h 6; norm_num [stableValue, bTerm] at h1; exact_mod_cast h1)

theorem deficitOrbits_two_ne_one : deficitOrbits 2 ≠ 1 := by
  rw [deficitOrbits_values.2.1]; decide

theorem notMem_exceptional_of_le {d : ℕ} (hd : d ≤ 1000) : d ∉ exceptional := fun h => by
  have := isLeast_exceptional.2 h
  unfold dStar at this
  omega

theorem dStar_mem_exceptional : dStar ∈ exceptional := isLeast_exceptional.1

/-- For `d = 1` no pair of legs is admissible. -/
theorem legMax_one : legMax 1 = 0 := by
  have h2 : Real.arcsin ((1 : ℝ) / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  unfold legMax
  refine (Finset.sup_eq_bot_iff _ _).2 ?_
  rintro ⟨x, y⟩ h
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
  obtain ⟨⟨⟨x1, x2⟩, y1, y2⟩, h⟩ := h
  obtain rfl : x = 1 := by omega
  obtain rfl : y = 1 := by omega
  norm_num at h
  norm_num at h2
  rw [h2] at h
  linarith [Real.pi_pos]

private theorem floor_ten : ⌊alpha * (100 : ℕ)⌋₊ = 103 := by
  have := alpha_bounds
  rw [Nat.floor_eq_iff (by push_cast; linarith)]
  push_cast
  constructor <;> linarith

theorem legMax_hundred : legMax 100 = 103 := by
  rw [(legMax_value (by decide)).1 (notMem_exceptional_of_le (by decide)), floor_ten]

theorem dStar_facts : dStar % 2 = 1 ∧ 10 ^ 40 < dStar ∧ dStar < 10 ^ 41 := by
  unfold dStar; norm_num

/-- The edge sum of a nondegenerate tetrahedron is not zero. -/
theorem edgeSum_ne_zero {p : Fin 4 → E3} (hp : AffineIndependent ℝ p) : edgeSum p ≠ 0 := by
  have h : 0 < dist (p 0) (p 1) := dist_pos.2 fun e => absurd (hp.injective e) (by decide)
  have h1 := dist_nonneg (x := p 0) (y := p 2)
  have h2 := dist_nonneg (x := p 0) (y := p 3)
  have h3 := dist_nonneg (x := p 1) (y := p 2)
  have h4 := dist_nonneg (x := p 1) (y := p 3)
  have h5 := dist_nonneg (x := p 2) (y := p 3)
  unfold edgeSum
  linarith

/-- The count depends on the edge sum: one tetrahedron for `(1, 6)`, none for `(1, 5)`. -/
theorem tetraCount_one_six_ne : tetraCount 1 6 ≠ tetraCount 1 5 := by
  rw [tetraCount_one_six, tetraCount_eq_zero (by decide)]
  decide

/-- The largest admissible sum of legs for `d = 100` is not `104`, although `α * 100 > 103.5`. -/
theorem legMax_hundred_ne : legMax 100 ≠ 104 := by
  rw [legMax_hundred]
  decide

/-- The predecessor of `d*` is not exceptional. -/
theorem dStar_pred_notMem : ¬ (dStar - 1 ∈ exceptional) := fun h => by
  have h1 := isLeast_exceptional.2 h
  have h2 := dStar_facts.2.1
  omega

/-! ### The hypotheses of the compared theorems can be met -/

theorem conjecture_4_13_nonvacuous :
    ∃ (d k : ℕ), ∃ _ : (k : ℝ) < (2 - √6 + √2) * d, True := by
  refine ⟨100, 96, ?_, trivial⟩
  have := alpha_bounds
  unfold alpha at this
  push_cast
  linarith

theorem stable_range_iff_nonvacuous :
    ∃ (d n : ℕ), ∃ _ : 2 ≤ d, ∃ _ : n ≤ 6 * d, True :=
  ⟨100, 504, by decide, by decide, trivial⟩

theorem legMax_value_nonvacuous : ∃ (d : ℕ), ∃ _ : 2 ≤ d, True := ⟨100, by decide, trivial⟩

theorem sharp_form_iff_nonvacuous : ∃ (d : ℕ), ∃ _ : 1 ≤ d, True := ⟨100, by decide, trivial⟩

theorem exceptional_stable_nonvacuous : ∃ (d : ℕ), ∃ _ : d ∈ exceptional, True :=
  ⟨dStar, dStar_mem_exceptional, trivial⟩

theorem printed_range_iff_nonvacuous : ∃ (d : ℕ), ∃ _ : 1 ≤ d, True := ⟨29, by decide, trivial⟩

theorem tetraCount_le_stableValue_nonvacuous : ∃ (d k : ℕ), ∃ _ : k ≤ 6 * d, True :=
  ⟨29, 28, by decide, trivial⟩

theorem deficitOrbits_eq_stableValue_nonvacuous : ∃ (_ : ℕ), True := ⟨28, trivial⟩

theorem realizable_of_large_edgeSum_nonvacuous :
    ∃ (D : ℝ) (x : Fin 4 → Fin 4 → ℝ), ∃ _ : ∀ i j, x i j = x j i,
      ∃ _ : ∀ i j, i ≠ j → 0 < x i j, ∃ _ : ∀ i j, i ≠ j → x i j ≤ D,
      ∃ _ : (4 + alpha) * D < x 0 1 + x 0 2 + x 0 3 + x 1 2 + x 1 3 + x 2 3, True := by
  have := alpha_bounds
  exact ⟨1, fun _ _ => 1, fun _ _ => rfl, fun _ _ _ => one_pos, fun _ _ _ => le_rfl,
    by linarith, trivial⟩

theorem formula_4_10_nonvacuous : ∃ (d : ℕ), ∃ _ : 1111 ≤ d, True := ⟨1111, le_rfl, trivial⟩

end EastHendriksenParkTetrahedra.Sanity
