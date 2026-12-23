/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EastHendriksenParkTetrahedra.Trig
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Module

/-!
# Four points whose two crossing segments have unit length

`U` and `V` are the two unit segments, which cross at parameters `l` and `m`.
The four sides are the distances between their end points.
-/

@[expose] public section

namespace EastHendriksenParkTetrahedra

open Real

/-- The side joining the two initial points. -/
noncomputable def s₁ (U V : E3) (l m : ℝ) : ℝ := ‖l • U - m • V‖
/-- The side from the end of `U` to the start of `V`. -/
noncomputable def s₂ (U V : E3) (l m : ℝ) : ℝ := ‖(1 - l) • U + m • V‖
/-- The side joining the two end points. -/
noncomputable def s₃ (U V : E3) (l m : ℝ) : ℝ := ‖(1 - l) • U - (1 - m) • V‖
/-- The side from the start of `U` to the end of `V`. -/
noncomputable def s₄ (U V : E3) (l m : ℝ) : ℝ := ‖l • U + (1 - m) • V‖

theorem norm_comb_sq (U V : E3) (a b : ℝ) :
    ‖a • U + b • V‖ ^ 2 = a ^ 2 * ‖U‖ ^ 2 + 2 * (a * b) * inner ℝ U V + b ^ 2 * ‖V‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

theorem norm_comb_sq' (U V : E3) (a b : ℝ) :
    ‖a • U - b • V‖ ^ 2 = a ^ 2 * ‖U‖ ^ 2 - 2 * (a * b) * inner ℝ U V + b ^ 2 * ‖V‖ ^ 2 := by
  have : a • U - b • V = a • U + (-b) • V := by module
  rw [this, norm_comb_sq]; ring

/-- With one unit side, the other three sides in terms of two half angles. -/
theorem unit_side_angles {U V : E3} (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) {l m : ℝ}
    (hl : 0 ≤ l) (hm : 0 ≤ m) (h1 : s₁ U V l m = 1) (h2 : s₂ U V l m ≤ 1)
    (h4 : s₄ U V l m ≤ 1) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ π / 6 ∧ 0 ≤ v ∧ v ≤ π / 6 ∧ s₂ U V l m = 2 * sin u ∧
      s₄ U V l m = 2 * sin v ∧ s₃ U V l m ^ 2
        = 3 - 2 * cos (2 * u) - 2 * cos (2 * v) + 2 * cos (2 * u + 2 * v) := by
  set g : ℝ := inner ℝ U V with hg
  have e1 : l ^ 2 - 2 * (l * m) * g + m ^ 2 = 1 := by
    have := norm_comb_sq' U V l m
    rw [show ‖l • U - m • V‖ = 1 from h1, hU, hV] at this
    linarith
  have e2 : s₂ U V l m ^ 2 = 2 - 2 * (l - m * g) := by
    unfold s₂; rw [norm_comb_sq, hU, hV]; linear_combination e1
  have e4 : s₄ U V l m ^ 2 = 2 - 2 * (m - l * g) := by
    unfold s₄; rw [norm_comb_sq, hU, hV]; linear_combination e1
  have e3 : s₃ U V l m ^ 2 = 3 - 2 * (l - m * g) - 2 * (m - l * g) - 2 * g := by
    unfold s₃; rw [norm_comb_sq', hU, hV]; linear_combination e1
  have g1 : g ^ 2 ≤ 1 := by
    have := abs_real_inner_le_norm U V
    rw [hU, hV, ← hg] at this
    rw [← sq_abs]; nlinarith [abs_nonneg g]
  have n2 : 0 ≤ s₂ U V l m := norm_nonneg _
  have n4 : 0 ≤ s₄ U V l m := norm_nonneg _
  set s := l - m * g with hs
  set t := m - l * g with ht
  have s1 : 1 / 2 ≤ s := by nlinarith
  have t1 : 1 / 2 ≤ t := by nlinarith
  have s2 : 1 - s ^ 2 = m ^ 2 * (1 - g ^ 2) := by rw [hs]; linear_combination -e1
  have t2 : 1 - t ^ 2 = l ^ 2 * (1 - g ^ 2) := by rw [ht]; linear_combination -e1
  have s3 : s ≤ 1 := by
    have : 0 ≤ 1 - s ^ 2 := by rw [s2]; exact mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  have t3 : t ≤ 1 := by
    have : 0 ≤ 1 - t ^ 2 := by rw [t2]; exact mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  have third : arccos (1 / 2) = π / 3 := by
    rw [← cos_pi_div_three]
    exact arccos_cos (by positivity) (by linarith [pi_pos])
  have cu : cos (2 * (arccos s / 2)) = s := by
    rw [mul_div_cancel₀ _ (two_ne_zero)]; exact cos_arccos (by linarith) s3
  have cv : cos (2 * (arccos t / 2)) = t := by
    rw [mul_div_cancel₀ _ (two_ne_zero)]; exact cos_arccos (by linarith) t3
  have bu : arccos s ≤ π / 3 := by rw [← third]; exact arccos_le_arccos s1
  have bv : arccos t ≤ π / 3 := by rw [← third]; exact arccos_le_arccos t1
  have nu := arccos_nonneg s
  have nv := arccos_nonneg t
  refine ⟨arccos s / 2, arccos t / 2, by linarith, by linarith, by linarith, by linarith,
    ?_, ?_, ?_⟩
  · have hsin : 0 ≤ sin (arccos s / 2) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
    rw [← sq_eq_sq₀ n2 (by linarith), e2, mul_pow, sin_sq_eq_half_sub, cu]; ring
  · have hsin : 0 ≤ sin (arccos t / 2) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
    rw [← sq_eq_sq₀ n4 (by linarith), e4, mul_pow, sin_sq_eq_half_sub, cv]; ring
  · rw [e3, cos_add, cu, cv, mul_div_cancel₀ _ (two_ne_zero), mul_div_cancel₀ _ (two_ne_zero),
      sin_arccos, sin_arccos, s2, t2, sqrt_mul (sq_nonneg _), sqrt_mul (sq_nonneg _),
      sqrt_sq hm, sqrt_sq hl]
    have r : √(1 - g ^ 2) ^ 2 = 1 - g ^ 2 := sq_sqrt (by linarith)
    rw [hs, ht]
    linear_combination 2 * l * m * r + 2 * g * e1

/-- The sum of the four sides. -/
noncomputable def sideSum (U V : E3) (l m : ℝ) : ℝ :=
  s₁ U V l m + s₂ U V l m + s₃ U V l m + s₄ U V l m

/-- The longest of the four sides. -/
noncomputable def sideMax (U V : E3) (l m : ℝ) : ℝ :=
  max (max (s₁ U V l m) (s₂ U V l m)) (max (s₃ U V l m) (s₄ U V l m))

theorem sideMax_le_iff {U V : E3} {l m a : ℝ} : sideMax U V l m ≤ a ↔
    s₁ U V l m ≤ a ∧ s₂ U V l m ≤ a ∧ s₃ U V l m ≤ a ∧ s₄ U V l m ≤ a := by
  unfold sideMax; simp only [max_le_iff]; tauto

/-- Exchange the end points of `U`. -/
theorem flipU (U V : E3) (l m : ℝ) : s₁ (-U) V (1 - l) m = s₂ U V l m ∧
    s₂ (-U) V (1 - l) m = s₁ U V l m ∧ s₃ (-U) V (1 - l) m = s₄ U V l m ∧
    s₄ (-U) V (1 - l) m = s₃ U V l m := by
  unfold s₁ s₂ s₃ s₄
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← norm_neg]; congr 1; module
  · rw [← norm_neg]; congr 1; module
  · rw [← norm_neg]; congr 1; module
  · rw [← norm_neg]; congr 1; module

/-- Exchange the end points of `V`. -/
theorem flipV (U V : E3) (l m : ℝ) : s₁ U (-V) l (1 - m) = s₄ U V l m ∧
    s₂ U (-V) l (1 - m) = s₃ U V l m ∧ s₃ U (-V) l (1 - m) = s₂ U V l m ∧
    s₄ U (-V) l (1 - m) = s₁ U V l m := by
  unfold s₁ s₂ s₃ s₄
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> module

theorem sideSum_flipU (U V : E3) (l m : ℝ) :
    sideSum (-U) V (1 - l) m = sideSum U V l m := by
  obtain ⟨a, b, c, d⟩ := flipU U V l m
  unfold sideSum; rw [a, b, c, d]; ring

theorem sideMax_flipU (U V : E3) (l m : ℝ) :
    sideMax (-U) V (1 - l) m = sideMax U V l m := by
  obtain ⟨a, b, c, d⟩ := flipU U V l m
  unfold sideMax; rw [a, b, c, d, max_comm (s₂ U V l m), max_comm (s₄ U V l m)]

theorem sideSum_flipV (U V : E3) (l m : ℝ) :
    sideSum U (-V) l (1 - m) = sideSum U V l m := by
  obtain ⟨a, b, c, d⟩ := flipV U V l m
  unfold sideSum; rw [a, b, c, d]; ring

theorem sideMax_flipV (U V : E3) (l m : ℝ) :
    sideMax U (-V) l (1 - m) = sideMax U V l m := by
  obtain ⟨a, b, c, d⟩ := flipV U V l m
  unfold sideMax; rw [a, b, c, d, max_comm, max_comm (s₂ U V l m), max_comm (s₄ U V l m)]

/-- The bound when the first side is a unit side. -/
theorem sideSum_le_of_s₁ {U V : E3} (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) {l m : ℝ}
    (hl : 0 ≤ l) (hm : 0 ≤ m) (h : sideMax U V l m ≤ 1) (h1 : s₁ U V l m = 1) :
    sideSum U V l m ≤ 2 + alpha := by
  obtain ⟨-, h2, h3, h4⟩ := sideMax_le_iff.1 h
  obtain ⟨u, v, a, b, c, d, e, f, g⟩ := unit_side_angles hU hV hl hm h1 h2 h4
  have := trig_core a b c d g
  unfold sideSum; linarith

/-- The bound when any side is a unit side. -/
theorem sideSum_le_of_max {U V : E3} (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) {l m : ℝ}
    (hl : 0 ≤ l) (hl' : l ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 1) (h : sideMax U V l m = 1) :
    sideSum U V l m ≤ 2 + alpha := by
  have hU' : ‖-U‖ = 1 := by rw [norm_neg, hU]
  have hV' : ‖-V‖ = 1 := by rw [norm_neg, hV]
  obtain ⟨h1, h2, h3, h4⟩ := sideMax_le_iff.1 h.le
  rcases h1.lt_or_eq with h1 | h1
  swap
  · exact sideSum_le_of_s₁ hU hV hl hm h.le h1
  rcases h2.lt_or_eq with h2 | h2
  swap
  · rw [← sideSum_flipU]
    exact sideSum_le_of_s₁ hU' hV (by linarith) hm (by rw [sideMax_flipU, h])
      (by rw [(flipU U V l m).1, h2])
  rcases h4.lt_or_eq with h4 | h4
  swap
  · rw [← sideSum_flipV]
    exact sideSum_le_of_s₁ hU hV' hl (by linarith) (by rw [sideMax_flipV, h])
      (by rw [(flipV U V l m).1, h4])
  rcases h3.lt_or_eq with h3 | h3
  swap
  · rw [← sideSum_flipU, ← sideSum_flipV]
    exact sideSum_le_of_s₁ hU' hV' (by linarith) (by linarith)
      (by rw [sideMax_flipV, sideMax_flipU, h])
      (by rw [(flipV (-U) V (1 - l) m).1, (flipU U V l m).2.2.2, h3])
  exact absurd h (max_lt (max_lt h1 h2) (max_lt h3 h4)).ne

theorem norm_affine_convex (X Y : E3) {a b θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ‖((1 - θ) * a + θ * b) • X + Y‖ ≤ (1 - θ) * ‖a • X + Y‖ + θ * ‖b • X + Y‖ := by
  have e : ((1 - θ) * a + θ * b) • X + Y = (1 - θ) • (a • X + Y) + θ • (b • X + Y) := by
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - θ)]

theorem sideSum_convex (U V : E3) (m : ℝ) {a b θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    sideSum U V ((1 - θ) * a + θ * b) m
      ≤ (1 - θ) * sideSum U V a m + θ * sideSum U V b m := by
  have e1 : ∀ t, s₁ U V t m = ‖t • U + (-(m • V))‖ := fun t => by
    unfold s₁; rw [sub_eq_add_neg]
  have e2 : ∀ t, s₂ U V t m = ‖t • (-U) + (U + m • V)‖ := fun t => by
    unfold s₂; congr 1; module
  have e3 : ∀ t, s₃ U V t m = ‖t • (-U) + (U - (1 - m) • V)‖ := fun t => by
    unfold s₃; congr 1; module
  have e4 : ∀ t, s₄ U V t m = ‖t • U + (1 - m) • V‖ := fun t => rfl
  unfold sideSum
  simp only [e1, e2, e3, e4]
  have a1 := norm_affine_convex U (-(m • V)) (a := a) (b := b) h0 h1
  have a2 := norm_affine_convex (-U) (U + m • V) (a := a) (b := b) h0 h1
  have a3 := norm_affine_convex (-U) (U - (1 - m) • V) (a := a) (b := b) h0 h1
  have a4 := norm_affine_convex U ((1 - m) • V) (a := a) (b := b) h0 h1
  linarith

theorem continuous_sideMax (U V : E3) (m : ℝ) : Continuous fun t => sideMax U V t m := by
  unfold sideMax s₁ s₂ s₃ s₄
  fun_prop

/-- Sliding the crossing point to the right reaches a point whose side sum is at most
`2 + alpha`. -/
theorem exists_right {U V : E3} (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) {l m : ℝ}
    (hl : 0 ≤ l) (hl' : l ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 1) (h : sideMax U V l m ≤ 1) :
    ∃ b, l ≤ b ∧ b ≤ 1 ∧ sideSum U V b m ≤ 2 + alpha := by
  rcases le_total (sideMax U V 1 m) 1 with h1 | h1
  · refine ⟨1, hl', le_rfl, ?_⟩
    obtain ⟨a1, -, -, a4⟩ := sideMax_le_iff.1 h1
    have a2 : s₂ U V 1 m = m := by
      unfold s₂; simp [norm_smul, hV, abs_of_nonneg hm]
    have a3 : s₃ U V 1 m = 1 - m := by
      unfold s₃; simp [norm_smul, hV, abs_of_nonneg (by linarith : 0 ≤ 1 - m)]
    have := alpha_bounds.1
    norm_num at this
    unfold sideSum; rw [a2, a3]; linarith
  · obtain ⟨b, ⟨b1, b2⟩, b3⟩ := intermediate_value_Icc hl'
      (continuous_sideMax U V m).continuousOn ⟨h, h1⟩
    exact ⟨b, b1, b2, sideSum_le_of_max hU hV (by linarith) b2 hm hm' b3⟩

theorem exists_left {U V : E3} (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) {l m : ℝ}
    (hl : 0 ≤ l) (hl' : l ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 1) (h : sideMax U V l m ≤ 1) :
    ∃ a, 0 ≤ a ∧ a ≤ l ∧ sideSum U V a m ≤ 2 + alpha := by
  obtain ⟨b, b1, b2, b3⟩ := exists_right (U := -U) (by rw [norm_neg, hU]) hV
    (l := 1 - l) (by linarith) (by linarith) hm hm' (by rw [sideMax_flipU]; exact h)
  refine ⟨1 - b, by linarith, by linarith, ?_⟩
  rw [← sideSum_flipU, sub_sub_cancel]; exact b3

/-- Two crossing unit segments with all four sides at most one. -/
theorem sideSum_le {U V : E3} (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) {l m : ℝ}
    (hl : 0 ≤ l) (hl' : l ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 1) (h : sideMax U V l m ≤ 1) :
    sideSum U V l m ≤ 2 + alpha := by
  obtain ⟨b, b1, -, b3⟩ := exists_right hU hV hl hl' hm hm' h
  obtain ⟨a, -, a2, a3⟩ := exists_left hU hV hl hl' hm hm' h
  rcases (a2.trans b1).lt_or_eq with hab | hab
  · have hba : 0 < b - a := by linarith
    have e : l = (1 - (l - a) / (b - a)) * a + (l - a) / (b - a) * b := by
      field_simp; ring
    have h0 : 0 ≤ (l - a) / (b - a) := div_nonneg (by linarith) hba.le
    have h1 : (l - a) / (b - a) ≤ 1 := by rw [div_le_one hba]; linarith
    have := sideSum_convex U V m (a := a) (b := b) h0 h1
    rw [← e] at this
    refine this.trans ?_
    nlinarith
  · have : l = a := by linarith
    rw [this]; exact a3

end EastHendriksenParkTetrahedra
