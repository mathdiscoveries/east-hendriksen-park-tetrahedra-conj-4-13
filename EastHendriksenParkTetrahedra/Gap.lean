/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EastHendriksenParkTetrahedra.Threshold
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Near the threshold

For crossing unit segments, let `0 < h ≤ 1/29` and `0 ≤ δ ≤ h/500`. If each of
the four sides is either `1` or at most `1 - h + δ`, and at most one side is `1`,
then the sum of the sides is strictly below `2 + α - δ`.
-/

@[expose] public section

namespace EastHendriksenParkTetrahedra

open Real

theorem half_sin_gap {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ π / 6) :
    (1 / 2 - sin u) / 2 ≤ sin ((π / 6 - u) / 2) := by
  have h : sin (π / 6) - sin u = 2 * sin ((π / 6 - u) / 2) * cos ((π / 6 + u) / 2) :=
    sin_sub_sin _ _
  rw [sin_pi_div_six] at h
  have h0 : 0 ≤ sin ((π / 6 - u) / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have h1 := cos_le_one ((π / 6 + u) / 2)
  nlinarith

theorem trig_gap_aux {u v c h δ : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 29) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ h / 500) (hu : 0 ≤ u) (hu' : u ≤ π / 6) (hv : 0 ≤ v)
    (hv' : v ≤ π / 6) (hvu : v ≤ u) (h2 : 2 * sin u ≤ 1 - h + δ)
    (hc : c ^ 2 = 3 - 2 * cos (2 * u) - 2 * cos (2 * v) + 2 * cos (2 * u + 2 * v)) :
    2 * sin u + 2 * sin v + c < 1 + alpha - δ := by
  have ha := alpha_bounds
  norm_num at ha
  rcases le_total (u + v) (π / 6) with hP | hP
  · have := trig_small hu hu' hv hv' hvu hP hc
    linarith
  have hl := trig_large hu hu' hv hv' hvu hP hc
  obtain ⟨l1, l2⟩ := loss_nonneg hu' hvu hP
  rcases le_total (u + v) (7 * π / 24) with hQ | hQ
  · have hD : cos ((u - v) / 2) - cos ((π / 3 - (u + v)) / 2)
        = 2 * sin ((π / 6 - v) / 2) * sin ((π / 6 - u) / 2) := by
      rw [cos_sub_cos]
      rw [show ((u - v) / 2 + (π / 3 - (u + v)) / 2) / 2 = (π / 6 - v) / 2 by ring,
        show ((u - v) / 2 - (π / 3 - (u + v)) / 2) / 2 = -((π / 6 - u) / 2) by ring, sin_neg]
      ring
    have g1 := half_sin_gap hu hu'
    have g2 : 1 / 48 ≤ sin ((π / 6 - v) / 2) := by
      have := mul_le_sin (x := (π / 6 - v) / 2) (by linarith) (by linarith [pi_pos])
      refine le_trans ?_ this
      rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]
      linarith
    have g3 : h / 100 ≤ cos ((u - v) / 2) - cos ((π / 3 - (u + v)) / 2) := by
      rw [hD]
      have g4 : (h - δ) / 4 ≤ sin ((π / 6 - u) / 2) := by linarith
      nlinarith [mul_nonneg (sub_nonneg.2 g2) (sub_nonneg.2 g4)]
    have g5 := cos_le_one (u + v - π / 4)
    have g6 := mul_nonneg (sub_nonneg.2 l1) (sub_nonneg.2 l2)
    have g7 : alpha * cos (u + v - π / 4) ≤ alpha := by nlinarith
    nlinarith
  · have g1 : cos (u + v - π / 4) ≤ 1 - 1 / 288 := by
      have a1 : cos (u + v - π / 4) ≤ cos (π / 24) :=
        cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos])
          (by linarith)
      have a2 := cos_le_one_sub_mul_cos_sq (x := π / 24)
        (by rw [abs_of_pos (by linarith [pi_pos])]; linarith [pi_pos])
      have a3 : 2 / π ^ 2 * (π / 24) ^ 2 = 1 / 288 := by
        have := pi_ne_zero
        field_simp; norm_num
      linarith
    have g6 := mul_nonneg (sub_nonneg.2 l2) (by linarith : (0 : ℝ) ≤
      cos (u + v) * (cos ((u - v) / 2) + cos ((π / 3 - (u + v)) / 2)) - sin ((u + v) / 2))
    nlinarith

theorem trig_gap {u v c h δ : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 29) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ h / 500) (hu : 0 ≤ u) (hu' : u ≤ π / 6) (hv : 0 ≤ v)
    (hv' : v ≤ π / 6) (h2 : 2 * sin u ≤ 1 - h + δ) (h4 : 2 * sin v ≤ 1 - h + δ)
    (hc : c ^ 2 = 3 - 2 * cos (2 * u) - 2 * cos (2 * v) + 2 * cos (2 * u + 2 * v)) :
    2 * sin u + 2 * sin v + c < 1 + alpha - δ := by
  rcases le_total v u with hvu | hvu
  · exact trig_gap_aux hh hh' hδ hδ' hu hu' hv hv' hvu h2 hc
  · have := trig_gap_aux (c := c) hh hh' hδ hδ' hv hv' hu hu' hvu h4
      (by rw [hc, add_comm (2 * v)]; ring)
    linarith

/-- Exactly one long side is not enough. -/
theorem sideSum_lt_one_side {U V : E3} (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) {l m h δ : ℝ}
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hh : 0 < h) (hh' : h ≤ 1 / 29) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ h / 500) (h1 : s₁ U V l m = 1) (h2 : s₂ U V l m ≤ 1 - h + δ)
    (h4 : s₄ U V l m ≤ 1 - h + δ) : sideSum U V l m < 2 + alpha - δ := by
  obtain ⟨u, v, a1, a2, a3, a4, a5, a6, a7⟩ :=
    unit_side_angles hU hV hl hm h1 (by linarith) (by linarith)
  have := trig_gap hh hh' hδ hδ' a1 a2 a3 a4 (by linarith) (by linarith) a7
  unfold sideSum
  linarith

/-- Four short sides are not enough. -/
theorem sideSum_lt_no_side {U V : E3} (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) {l m h δ : ℝ}
    (hl : 0 ≤ l) (hl' : l ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 1) (hh : 0 < h) (hh' : h ≤ 1 / 29)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ h / 500) (h1 : s₁ U V l m ≤ 1 - h + δ)
    (h2 : s₂ U V l m ≤ 1 - h + δ) (h3 : s₃ U V l m ≤ 1 - h + δ)
    (h4 : s₄ U V l m ≤ 1 - h + δ) : sideSum U V l m < 2 + alpha - δ := by
  set t : ℝ := h / 2 with ht
  have t0 : 0 ≤ t := by linarith
  set l' : ℝ := l + t * (l - 1 / 2) with hl1
  set m' : ℝ := m + t * (m - 1 / 2) with hm1
  set Z : E3 := (l - 1 / 2) • U - (m - 1 / 2) • V with hZ
  have hZ1 : ‖t • Z‖ ≤ t := by
    rw [norm_smul, Real.norm_of_nonneg t0]
    have : ‖Z‖ ≤ 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, hU, hV, Real.norm_eq_abs, Real.norm_eq_abs]
      have : |l - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      have : |m - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    nlinarith
  have b1 : s₁ U V l' m' ≤ 1 := by
    have : l' • U - m' • V = (l • U - m • V) + t • Z := by rw [hl1, hm1, hZ]; module
    unfold s₁ at *; rw [this]; refine (norm_add_le _ _).trans ?_; linarith
  have b2 : s₂ U V l' m' ≤ 1 := by
    have : (1 - l') • U + m' • V = ((1 - l) • U + m • V) - t • Z := by
      rw [hl1, hm1, hZ]; module
    unfold s₂ at *; rw [this]; refine (norm_sub_le _ _).trans ?_; linarith
  have b3 : s₃ U V l' m' ≤ 1 := by
    have : (1 - l') • U - (1 - m') • V = ((1 - l) • U - (1 - m) • V) - t • Z := by
      rw [hl1, hm1, hZ]; module
    unfold s₃ at *; rw [this]; refine (norm_sub_le _ _).trans ?_; linarith
  have b4 : s₄ U V l' m' ≤ 1 := by
    have : l' • U + (1 - m') • V = (l • U + (1 - m) • V) + t • Z := by
      rw [hl1, hm1, hZ]; module
    unfold s₄ at *; rw [this]; refine (norm_add_le _ _).trans ?_; linarith
  -- the moved configuration is coplanar
  let p : Fin 4 → E3 := ![0, U, l' • U - m' • V, l' • U + (1 - m') • V]
  have c01 : dist (p 0) (p 1) = 1 := by
    change dist 0 U = 1; rw [dist_zero_left, hU]
  have c02 : dist (p 0) (p 2) = s₁ U V l' m' := by
    change dist 0 (l' • U - m' • V) = _; rw [dist_zero_left]; rfl
  have c03 : dist (p 0) (p 3) = s₄ U V l' m' := by
    change dist 0 (l' • U + (1 - m') • V) = _; rw [dist_zero_left]; rfl
  have c12 : dist (p 1) (p 2) = s₂ U V l' m' := by
    change dist U (l' • U - m' • V) = _
    rw [dist_eq_norm]; unfold s₂; congr 1; module
  have c13 : dist (p 1) (p 3) = s₃ U V l' m' := by
    change dist U (l' • U + (1 - m') • V) = _
    rw [dist_eq_norm]; unfold s₃; congr 1; module
  have c23 : dist (p 2) (p 3) = 1 := by
    change dist (l' • U - m' • V) (l' • U + (1 - m') • V) = 1
    rw [dist_eq_norm, show l' • U - m' • V - (l' • U + (1 - m') • V) = -V by module,
      norm_neg, hV]
  have hp : ¬ AffineIndependent ℝ p := by
    rw [affineIndependent_iff_vdet]
    push Not
    simp [vdet, p]
    ring
  have hle : ∀ i j, dist (p i) (p j) ≤ 1 := by
    refine all_of_len (P := fun a _ => a ≤ 1) (q := p) zero_le_one fun i => ?_
    fin_cases i
    · exact c01.le
    · exact c23.le
    · exact c02.le.trans b1
    · exact c13.le.trans b3
    · exact c03.le.trans b4
    · exact c12.le.trans b2
  have hS := coplanar_edgeSum_le hp hle
  unfold edgeSum at hS
  rw [c01, c02, c03, c12, c13, c23] at hS
  -- convexity towards the common midpoint
  have key : ∀ W W' C : E3, (1 + t) • W = W' + t • C → (1 + t) * ‖W‖ ≤ ‖W'‖ + t * ‖C‖ := by
    intro W W' C e
    have := norm_add_le W' (t • C)
    rwa [← e, norm_smul, norm_smul, Real.norm_of_nonneg t0,
      Real.norm_of_nonneg (by linarith)] at this
  have e1 := key (l • U - m • V) (l' • U - m' • V) ((1 / 2 : ℝ) • (U - V))
    (by rw [hl1, hm1]; module)
  have e2 := key ((1 - l) • U + m • V) ((1 - l') • U + m' • V) ((1 / 2 : ℝ) • (U + V))
    (by rw [hl1, hm1]; module)
  have e3 := key ((1 - l) • U - (1 - m) • V) ((1 - l') • U - (1 - m') • V)
    ((1 / 2 : ℝ) • (U - V)) (by rw [hl1, hm1]; module)
  have e4 := key (l • U + (1 - m) • V) (l' • U + (1 - m') • V) ((1 / 2 : ℝ) • (U + V))
    (by rw [hl1, hm1]; module)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at e1 e2 e3 e4
  have hpar := parallelogram_law_with_norm ℝ U V
  rw [hU, hV] at hpar
  have hC : ‖U + V‖ + ‖U - V‖ ≤ 2.83 := by
    nlinarith [sq_nonneg (‖U + V‖ - ‖U - V‖), norm_nonneg (U + V), norm_nonneg (U - V)]
  have ha := alpha_bounds
  norm_num at ha
  have hT : (1 + t) * sideSum U V l m ≤ 2 + alpha + t * 2.83 := by
    unfold sideSum
    unfold s₁ s₂ s₃ s₄ at *
    have := mul_le_mul_of_nonneg_left hC t0
    linarith
  by_contra hn
  push Not at hn
  have h5 := mul_le_mul_of_nonneg_left hn (by linarith : (0 : ℝ) ≤ 1 + t)
  have h6 : t * (2 + alpha - 2.83) ≤ (1 + t) * δ := by linarith
  have h7 : t * (1 / 5) ≤ t * (2 + alpha - 2.83) :=
    mul_le_mul_of_nonneg_left (by norm_num; linarith) t0
  have h8 : (1 + t) * δ ≤ 2 * δ := mul_le_mul_of_nonneg_right (by linarith) hδ
  linarith

/-- Near the threshold two adjacent sides are long. -/
theorem two_sides {U V : E3} (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) {l m h δ : ℝ}
    (hl : 0 ≤ l) (hl' : l ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 1) (hh : 0 < h) (hh' : h ≤ 1 / 29)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ h / 500) (hs : 2 + alpha - δ ≤ sideSum U V l m)
    (h1 : s₁ U V l m = 1 ∨ s₁ U V l m ≤ 1 - h + δ)
    (h2 : s₂ U V l m = 1 ∨ s₂ U V l m ≤ 1 - h + δ)
    (h3 : s₃ U V l m = 1 ∨ s₃ U V l m ≤ 1 - h + δ)
    (h4 : s₄ U V l m = 1 ∨ s₄ U V l m ≤ 1 - h + δ) :
    (s₁ U V l m = 1 ∧ s₂ U V l m = 1) ∨ (s₂ U V l m = 1 ∧ s₃ U V l m = 1) ∨
      (s₃ U V l m = 1 ∧ s₄ U V l m = 1) ∨ (s₄ U V l m = 1 ∧ s₁ U V l m = 1) := by
  have hU' : ‖-U‖ = 1 := by rw [norm_neg, hU]
  have hV' : ‖-V‖ = 1 := by rw [norm_neg, hV]
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3, n4⟩ := hcon
  obtain ⟨f1, f2, f3, f4⟩ := flipU U V l m
  obtain ⟨g1, g2, g3, g4⟩ := flipV U V l m
  have fS := sideSum_flipU U V l m
  have gS := sideSum_flipV U V l m
  obtain ⟨k1, k2, k3, k4⟩ := flipV (-U) V (1 - l) m
  have kS := sideSum_flipV (-U) V (1 - l) m
  by_cases c1 : s₁ U V l m = 1
  · exact absurd hs (not_le.2 (sideSum_lt_one_side hU hV hl hm hh hh' hδ hδ' c1
      (h2.resolve_left (n1 c1)) (h4.resolve_left fun h => n4 h c1)))
  by_cases c2 : s₂ U V l m = 1
  · have := sideSum_lt_one_side hU' hV (by linarith) hm hh hh' hδ hδ' (f1.trans c2)
      (f2.le.trans (h1.resolve_left c1)) (f4.le.trans (h3.resolve_left (n2 c2)))
    linarith
  by_cases c4 : s₄ U V l m = 1
  · have := sideSum_lt_one_side hU hV' hl (by linarith) hh hh' hδ hδ' (g1.trans c4)
      (g2.le.trans (h3.resolve_left fun h => n3 h c4)) (g4.le.trans (h1.resolve_left c1))
    linarith
  by_cases c3 : s₃ U V l m = 1
  · have := sideSum_lt_one_side hU' hV' (by linarith) (by linarith) hh hh' hδ hδ'
      ((k1.trans f4).trans c3) ((k2.trans f3).le.trans (h4.resolve_left c4))
      ((k4.trans f1).le.trans (h2.resolve_left c2))
    linarith
  exact absurd hs (not_le.2 (sideSum_lt_no_side hU hV hl hl' hm hm' hh hh' hδ hδ'
    (h1.resolve_left c1) (h2.resolve_left c2) (h3.resolve_left c3) (h4.resolve_left c4)))

end EastHendriksenParkTetrahedra
