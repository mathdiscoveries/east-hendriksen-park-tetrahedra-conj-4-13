/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EastHendriksenParkTetrahedra.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The trigonometric estimate for four points with a unit side

For two crossing unit diagonals with one unit side and both adjacent sides at
most one, write the adjacent sides as `2 sin u` and `2 sin v` with
`u, v ∈ [0, π / 6]`. The opposite side `c` satisfies
`c² = 3 - 2 cos (2u) - 2 cos (2v) + 2 cos (2u + 2v)`.
-/

@[expose] public section

namespace EastHendriksenParkTetrahedra

open Real

theorem alpha_eq_sin : alpha = 4 * sin (π / 12) := by
  have h : sin (π / 12) = sin (π / 4) * cos (π / 6) - cos (π / 4) * sin (π / 6) := by
    rw [← sin_sub]; congr 1; ring
  rw [h, sin_pi_div_four, cos_pi_div_six, cos_pi_div_four, sin_pi_div_six, alpha]
  have : √6 = √2 * √3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [this]; ring

theorem alpha_sq : alpha ^ 2 = 8 - 4 * √3 := by
  have h : √6 = √2 * √3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [alpha, h]
  linear_combination (√3 ^ 2 - 2 * √3 + 1) * h2 + 2 * h3

theorem sqrt3_bounds : 1.7320508 < √3 ∧ √3 < 1.7320509 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem alpha_pos : 0 < alpha := by
  have : √2 < √6 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold alpha; linarith

theorem alpha_bounds : 1.03527 < alpha ∧ alpha < 1.03528 := by
  have h := alpha_sq
  have h3 := sqrt3_bounds
  have hp := alpha_pos
  constructor
  · by_contra hn
    push Not at hn
    have : alpha ^ 2 ≤ 1.03527 ^ 2 := pow_le_pow_left₀ hp.le hn 2
    norm_num at this h3 ⊢
    linarith [h3.1, h3.2]
  · by_contra hn
    push Not at hn
    have : (1.03528 : ℝ) ^ 2 ≤ alpha ^ 2 := pow_le_pow_left₀ (by norm_num) hn 2
    norm_num at this h3 ⊢
    linarith [h3.1, h3.2]

/-- Comparison of a side `c` with its extreme value `c₁`. -/
theorem side_compare {S X C C₁ c c₁ : ℝ} (hX : 0 ≤ X) (hC₁ : 0 ≤ C₁)
    (hC : C₁ ≤ C) (hc : c ≤ 1) (hc₁' : 0 ≤ c₁) (hc₁ : c₁ ≤ 1)
    (h : c₁ ^ 2 - c ^ 2 = 8 * X * (C ^ 2 - C₁ ^ 2)) :
    4 * S * C + c ≤ 4 * S * C₁ + c₁ - 4 * (C - C₁) * (X * (C + C₁) - S) := by
  have h1 : 0 ≤ X * ((C - C₁) * (C + C₁)) :=
    mul_nonneg hX (mul_nonneg (by linarith) (by linarith))
  have h2 : (c₁ - c) * (c₁ + c) = 8 * (X * ((C - C₁) * (C + C₁))) := by
    linear_combination h
  have h3 : c ≤ c₁ := by
    by_contra hn
    push Not at hn
    have : c₁ ^ 2 < c ^ 2 := pow_lt_pow_left₀ hn hc₁' (by norm_num)
    nlinarith
  have h4 : (c₁ - c) * (c₁ + c) ≤ (c₁ - c) * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-- The side `c` in half-angle form. -/
theorem side_sq {u v c : ℝ}
    (h : c ^ 2 = 3 - 2 * cos (2 * u) - 2 * cos (2 * v) + 2 * cos (2 * u + 2 * v)) :
    c ^ 2 = 1 + 4 * cos (u + v) * (cos (u + v) - cos (u - v)) := by
  have e1 : cos (2 * u) = cos ((u + v) + (u - v)) := by congr 1; ring
  have e2 : cos (2 * v) = cos ((u + v) - (u - v)) := by congr 1; ring
  have e3 : cos (2 * u + 2 * v) = 2 * cos (u + v) ^ 2 - 1 := by
    rw [← cos_two_mul]; congr 1; ring
  rw [h, e1, e2, e3, cos_add (u + v) (u - v), cos_sub (u + v) (u - v)]
  ring

theorem sin_add_sin_half (u v : ℝ) :
    sin u + sin v = 2 * sin ((u + v) / 2) * cos ((u - v) / 2) := by
  have e1 : sin u = sin ((u + v) / 2 + (u - v) / 2) := by congr 1; ring
  have e2 : sin v = sin ((u + v) / 2 - (u - v) / 2) := by congr 1; ring
  rw [e1, e2, sin_add, sin_sub]; ring

theorem cos_half_sq (x : ℝ) : cos x = 2 * cos (x / 2) ^ 2 - 1 := by
  rw [← cos_two_mul]; congr 1; ring

theorem side_le_one {u v c : ℝ} (hu : 0 ≤ u) (hu' : u ≤ π / 6) (hv : 0 ≤ v)
    (hv' : v ≤ π / 6) (hvu : v ≤ u)
    (h : c ^ 2 = 3 - 2 * cos (2 * u) - 2 * cos (2 * v) + 2 * cos (2 * u + 2 * v)) :
    c ≤ 1 := by
  have hpi := pi_pos
  have h1 := side_sq h
  have h2 : cos (u + v) ≤ cos (u - v) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have h3 : 0 ≤ cos (u + v) := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have h4 : c ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- The large-angle case, with an explicit loss term. -/
theorem trig_large {u v c : ℝ} (hu : 0 ≤ u) (hu' : u ≤ π / 6) (hv : 0 ≤ v)
    (hv' : v ≤ π / 6) (hvu : v ≤ u) (hP : π / 6 ≤ u + v)
    (h : c ^ 2 = 3 - 2 * cos (2 * u) - 2 * cos (2 * v) + 2 * cos (2 * u + 2 * v)) :
    2 * sin u + 2 * sin v + c ≤ 1 + alpha * cos (u + v - π / 4)
      - 4 * (cos ((u - v) / 2) - cos ((π / 3 - (u + v)) / 2))
        * (cos (u + v) * (cos ((u - v) / 2) + cos ((π / 3 - (u + v)) / 2))
          - sin ((u + v) / 2)) := by
  have hpi := pi_pos
  have h1 := side_sq h
  have e1 : cos (u + v) - cos (π / 3 - (u + v)) = cos (u + v + π / 3) := by
    rw [cos_sub (π / 3) (u + v), cos_add (u + v) (π / 3), cos_pi_div_three]; ring
  have e2 : 1 + 4 * cos (u + v) * cos (u + v + π / 3)
      = (2 * sin (π / 3 - (u + v))) ^ 2 := by
    rw [cos_add (u + v) (π / 3), sin_sub (π / 3) (u + v), cos_pi_div_three,
      sin_pi_div_three]
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs := sin_sq_add_cos_sq (u + v)
    linear_combination -(cos (u + v)) ^ 2 * h3 - hs
  have key := side_compare (S := sin ((u + v) / 2)) (X := cos (u + v))
    (C := cos ((u - v) / 2)) (C₁ := cos ((π / 3 - (u + v)) / 2)) (c := c)
    (c₁ := 2 * sin (π / 3 - (u + v)))
    (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
    (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
    (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith))
    (side_le_one hu hu' hv hv' hvu h)
    (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
    (by
      have : sin (π / 3 - (u + v)) ≤ sin (π / 6) :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      rw [sin_pi_div_six] at this; linarith)
    (by
      have a1 := cos_half_sq (u - v)
      have a2 := cos_half_sq (π / 3 - (u + v))
      rw [← e2, ← e1, h1]
      linear_combination 4 * cos (u + v) * (a1 - a2))
  have s1 := sin_add_sin_half u v
  have s2 := sin_add_sin_half (π / 6) (u + v - π / 6)
  have e3 : (π / 6 + (u + v - π / 6)) / 2 = (u + v) / 2 := by ring
  have e4 : (π / 6 - (u + v - π / 6)) / 2 = (π / 3 - (u + v)) / 2 := by ring
  rw [e3, e4, sin_pi_div_six] at s2
  have s3 := sin_add_sin_half (u + v - π / 6) (π / 3 - (u + v))
  have e5 : (u + v - π / 6 + (π / 3 - (u + v))) / 2 = π / 12 := by ring
  have e6 : (u + v - π / 6 - (π / 3 - (u + v))) / 2 = u + v - π / 4 := by ring
  rw [e5, e6] at s3
  rw [alpha_eq_sin]
  linarith

/-- The small-angle case. -/
theorem trig_small {u v c : ℝ} (hu : 0 ≤ u) (hu' : u ≤ π / 6) (hv : 0 ≤ v)
    (hv' : v ≤ π / 6) (hvu : v ≤ u) (hP : u + v ≤ π / 6)
    (h : c ^ 2 = 3 - 2 * cos (2 * u) - 2 * cos (2 * v) + 2 * cos (2 * u + 2 * v)) :
    2 * sin u + 2 * sin v + c ≤ 2 := by
  have hpi := pi_pos
  have h1 := side_sq h
  have key := side_compare (S := sin ((u + v) / 2)) (X := cos (u + v))
    (C := cos ((u - v) / 2)) (C₁ := cos ((u + v) / 2)) (c := c) (c₁ := 1)
    (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
    (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
    (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith))
    (side_le_one hu hu' hv hv' hvu h) (by norm_num) le_rfl
    (by
      have a1 := cos_half_sq (u - v)
      have a2 := cos_half_sq (u + v)
      rw [h1]
      linear_combination 4 * cos (u + v) * (a1 - a2))
  have s1 := sin_add_sin_half u v
  have s2 := sin_two_mul ((u + v) / 2)
  have e : 2 * ((u + v) / 2) = u + v := by ring
  rw [e] at s2
  have s3 : sin (u + v) ≤ sin (π / 6) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [sin_pi_div_six] at s3
  have c1 : cos ((u + v) / 2) ≤ cos ((u - v) / 2) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have x1 : 1 / 2 ≤ cos (u + v) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have c2 : 1 / 2 ≤ cos ((u + v) / 2) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have s4 : sin ((u + v) / 2) ≤ 1 / 2 := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have pos : 0 ≤ cos (u + v) * (cos ((u - v) / 2) + cos ((u + v) / 2)) - sin ((u + v) / 2) := by
    nlinarith
  have := mul_nonneg (sub_nonneg.2 c1) pos
  linarith

/-- The loss factor in `trig_large` is nonnegative. -/
theorem loss_nonneg {u v : ℝ} (hu' : u ≤ π / 6)
    (hvu : v ≤ u) (hP : π / 6 ≤ u + v) :
    2 / 5 ≤ cos (u + v) * (cos ((u - v) / 2) + cos ((π / 3 - (u + v)) / 2))
          - sin ((u + v) / 2)
      ∧ cos ((π / 3 - (u + v)) / 2) ≤ cos ((u - v) / 2) := by
  have hpi := pi_pos
  have x1 : 1 / 2 ≤ cos (u + v) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have g : 9 / 10 ≤ cos (π / 12) := by
    have a := cos_half_sq (π / 6)
    rw [cos_pi_div_six] at a
    have e : π / 6 / 2 = π / 12 := by ring
    rw [e] at a
    have b := sqrt3_bounds.1
    have p : 0 ≤ cos (π / 12) :=
      cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    norm_num at b
    nlinarith
  have c1 : cos (π / 12) ≤ cos ((π / 3 - (u + v)) / 2) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have c2 : cos ((π / 3 - (u + v)) / 2) ≤ cos ((u - v) / 2) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have s4 : sin ((u + v) / 2) ≤ 1 / 2 := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  exact ⟨by nlinarith, c2⟩

theorem trig_core {u v c : ℝ} (hu : 0 ≤ u) (hu' : u ≤ π / 6) (hv : 0 ≤ v)
    (hv' : v ≤ π / 6)
    (h : c ^ 2 = 3 - 2 * cos (2 * u) - 2 * cos (2 * v) + 2 * cos (2 * u + 2 * v)) :
    2 * sin u + 2 * sin v + c ≤ 1 + alpha := by
  wlog hvu : v ≤ u generalizing u v
  · have := this hv hv' hu hu' (by rw [h, add_comm (2 * v)]; ring) (le_of_not_ge hvu)
    linarith
  have ha := alpha_bounds
  norm_num at ha
  rcases le_total (u + v) (π / 6) with hP | hP
  · have := trig_small hu hu' hv hv' hvu hP h
    linarith [ha.1]
  · have h1 := trig_large hu hu' hv hv' hvu hP h
    obtain ⟨h2, h3⟩ := loss_nonneg hu' hvu hP
    have h4 := cos_le_one (u + v - π / 4)
    have h5 := mul_nonneg (sub_nonneg.2 h3) (le_trans (by norm_num) h2)
    nlinarith [ha.1]

end EastHendriksenParkTetrahedra
