/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EastHendriksenParkTetrahedra.Count
public import Mathlib.Tactic.FieldSimp

/-!
# The two legs

The arcsine condition as a quadratic inequality, the exceptional set `E`, and
the value of `legMax`.
-/

@[expose] public section

namespace EastHendriksenParkTetrahedra

open Real

/-- The arcsine condition is a quadratic inequality. -/
theorem legs_iff {d x y : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hx' : x ≤ d) (hy : 0 ≤ y)
    (hy' : y ≤ d) :
    arcsin (x / (2 * d)) + arcsin (y / (2 * d)) ≤ π / 6
      ↔ x ^ 2 + y ^ 2 + √3 * (x * y) ≤ d ^ 2 := by
  have key : ∀ z, 0 ≤ z → z ≤ d → 0 ≤ z / (2 * d) ∧ z / (2 * d) ≤ 1 / 2 := by
    intro z hz hz'
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨a0, a1⟩ := key x hx hx'
  obtain ⟨b0, b1⟩ := key y hy hy'
  have ex : x = 2 * d * (x / (2 * d)) := by field_simp
  have ey : y = 2 * d * (y / (2 * d)) := by field_simp
  set a := x / (2 * d) with ha
  set b := y / (2 * d) with hb
  have A0 := arcsin_nonneg.2 a0
  have B0 := arcsin_nonneg.2 b0
  have A1 : arcsin a ≤ π / 6 := by
    rw [arcsin_le_iff_le_sin' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, sin_pi_div_six]
    exact a1
  have B1 : arcsin b ≤ π / 6 := by
    rw [arcsin_le_iff_le_sin' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, sin_pi_div_six]
    exact b1
  have h1 : arcsin a + arcsin b ≤ π / 6 ↔ cos (π / 6) ≤ cos (arcsin a + arcsin b) :=
    (strictAntiOn_cos.le_iff_ge ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      ⟨by linarith, by linarith [pi_pos]⟩).symm
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  rw [h1, cos_pi_div_six, cos_add, sin_arcsin (by linarith) (by linarith),
    sin_arcsin (by linarith) (by linarith), cos_arcsin, cos_arcsin,
    ← sqrt_mul (by nlinarith), le_sub_iff_add_le,
    le_sqrt (by positivity) (mul_nonneg (by nlinarith) (by nlinarith))]
  rw [ex, ey]
  have e : (2 * d * a) ^ 2 + (2 * d * b) ^ 2 + √3 * (2 * d * a * (2 * d * b))
      = d ^ 2 * (4 * (a ^ 2 + b ^ 2 + √3 * (a * b))) := by ring
  rw [e]
  have hd2 : 0 < d ^ 2 := by positivity
  constructor
  · intro h
    have : 4 * (a ^ 2 + b ^ 2 + √3 * (a * b)) ≤ 1 := by nlinarith
    nlinarith
  · intro h
    have : 4 * (a ^ 2 + b ^ 2 + √3 * (a * b)) ≤ 1 := by
      by_contra hn
      push Not at hn
      nlinarith
    nlinarith

theorem alpha_sq_mul : alpha ^ 2 * (2 + √3) = 4 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  rw [alpha_sq]; nlinarith

/-- The quadratic form in terms of the sum and the difference. -/
theorem legs_form (x y : ℝ) : 4 * (x ^ 2 + y ^ 2 + √3 * (x * y))
    = (2 + √3) * (x + y) ^ 2 + (2 - √3) * (x - y) ^ 2 := by ring

theorem sum_le_iff {d s : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) :
    (2 + √3) * s ^ 2 ≤ 4 * d ^ 2 ↔ s ≤ alpha * d := by
  have ha := alpha_pos
  have h3 : 0 < 2 + √3 := by positivity
  rw [← sq_le_sq₀ hs (by positivity)]
  have e : (2 + √3) * (alpha * d) ^ 2 = 4 * d ^ 2 := by
    rw [← alpha_sq_mul]; ring
  rw [← e]
  exact mul_le_mul_iff_right₀ h3

theorem legs_sum_le {d x y : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ 2 + y ^ 2 + √3 * (x * y) ≤ d ^ 2) : x + y ≤ alpha * d := by
  rw [← sum_le_iff hd (by positivity)]
  have := legs_form x y
  have h3 : 0 < 2 - √3 := by have := sqrt3_bounds.2; norm_num at this; linarith
  nlinarith [mul_nonneg h3.le (sq_nonneg (x - y))]

/-- Membership in `E` by the quadratic form. -/
theorem exceptional_iff {d : ℕ} : d ∈ exceptional ↔ ∃ m : ℕ, ⌊alpha * d⌋₊ = 2 * m + 1 ∧
    (d : ℝ) ^ 2 < (m : ℝ) ^ 2 + (m + 1) ^ 2 + √3 * (m * (m + 1)) := by
  refine exists_congr fun m => and_congr_right fun h => ?_
  have hf : ((2 * m + 1 : ℕ) : ℝ) ≤ alpha * d := by
    rw [← h]; exact Nat.floor_le (mul_nonneg alpha_pos.le d.cast_nonneg)
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h'
    · simp at h
    · exact h'
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha := alpha_bounds.2
  norm_num at ha
  have hmd : m + 1 ≤ d := by
    have : (2 * m + 1 : ℝ) < 2 * d := by push_cast at hf; nlinarith
    have : 2 * m + 1 < 2 * d := by exact_mod_cast this
    omega
  have hmd' : (m + 1 : ℝ) ≤ d := by exact_mod_cast hmd
  rw [← not_le, ← not_le, legs_iff (by linarith) (by positivity) (by linarith) (by positivity)
    hmd']

/-- An exceptional `d` is at least 29 and `α d` is just above an odd integer. -/
theorem exceptional_facts {d m : ℕ} (h : ⌊alpha * d⌋₊ = 2 * m + 1)
    (h' : (d : ℝ) ^ 2 < (m : ℝ) ^ 2 + (m + 1) ^ 2 + √3 * (m * (m + 1))) :
    29 ≤ d ∧ 0 ≤ alpha * d - (2 * m + 1) ∧ alpha * d - (2 * m + 1) ≤ 1 / 500 := by
  have ha := alpha_bounds
  norm_num at ha
  have h3 := sqrt3_bounds
  norm_num at h3
  have hn : 0 ≤ alpha * d := mul_nonneg alpha_pos.le d.cast_nonneg
  have hf := Nat.floor_le hn
  have hf' := Nat.lt_floor_add_one (alpha * d)
  rw [h] at hf hf'
  push_cast at hf hf'
  have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have h29 : 29 ≤ d := by
    by_contra hlt
    push Not at hlt
    have hd1 : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | h'
      · simp at h
      · exact h'
    have hd28 : (d : ℝ) ≤ 28 := by exact_mod_cast (by omega : d ≤ 28)
    have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have e1 : (d : ℝ) < 2 * m + 2 := by nlinarith
    have e2 : (2 * m + 1 : ℝ) < d + 1 := by nlinarith
    have e1' : d < 2 * m + 2 := by exact_mod_cast e1
    have e2' : 2 * m + 1 < d + 1 := by exact_mod_cast e2
    have : d = 2 * m + 1 := by omega
    have e3 : (d : ℝ) = 2 * m + 1 := by exact_mod_cast this
    rw [e3] at h'
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    nlinarith [mul_nonneg hm (by linarith : (0 : ℝ) ≤ (m : ℝ) + 1)]
  refine ⟨h29, by linarith, ?_⟩
  have hd29 : (29 : ℝ) ≤ d := by exact_mod_cast h29
  have e := legs_form m (m + 1)
  have e2 : (2 + √3) * (alpha * d) ^ 2 = 4 * d ^ 2 := by
    rw [← alpha_sq_mul]; ring
  set φ := alpha * d - (2 * m + 1) with hφ
  have e3 : alpha * d = φ + (2 * m + 1) := by rw [hφ]; ring
  have hφ0 : 0 ≤ φ := by linarith
  have e4 : (2 + √3) * ((alpha * d) ^ 2 - (2 * m + 1) ^ 2) < 2 - √3 := by nlinarith
  have hq : (29 : ℝ) ≤ 2 * m + 1 := by
    have h1 : (30 : ℝ) ≤ 2 * m + 1 + 1 := by
      have : (30 : ℝ) < alpha * d + 0.1 := by nlinarith
      have h2 : (29 : ℝ) < 2 * m + 2 := by linarith
      have h3 : 29 < 2 * m + 2 := by exact_mod_cast h2
      have : 30 ≤ 2 * m + 1 + 1 := by omega
      exact_mod_cast this
    linarith
  have e5 : (alpha * d) ^ 2 - (2 * m + 1) ^ 2 = φ * (φ + 2 * (2 * m + 1)) := by
    rw [e3]; ring
  have e6 : φ * 58 ≤ φ * (φ + 2 * (2 * m + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hφ0
  rw [e5] at e4
  have e7 : (2 + √3) * (φ * 58) ≤ (2 + √3) * (φ * (φ + 2 * (2 * m + 1))) :=
    mul_le_mul_of_nonneg_left e6 (by linarith)
  by_contra hcon
  push Not at hcon
  nlinarith

/-- The feasible pairs of legs. -/
def LegPair (d x y : ℕ) : Prop :=
  1 ≤ x ∧ x ≤ d ∧ 1 ≤ y ∧ y ≤ d ∧ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 + √3 * (x * y) ≤ (d : ℝ) ^ 2

theorem legPair_iff {d x y : ℕ} : LegPair d x y ↔ (1 ≤ x ∧ x ≤ d) ∧ (1 ≤ y ∧ y ≤ d) ∧
    arcsin ((x : ℝ) / (2 * d)) + arcsin ((y : ℝ) / (2 * d)) ≤ π / 6 := by
  unfold LegPair
  constructor
  · rintro ⟨a, b, c, e, f⟩
    refine ⟨⟨a, b⟩, ⟨c, e⟩, (legs_iff ?_ ?_ ?_ ?_ ?_).2 f⟩
    · exact_mod_cast a.trans b
    · positivity
    · exact_mod_cast b
    · positivity
    · exact_mod_cast e
  · rintro ⟨⟨a, b⟩, ⟨c, e⟩, f⟩
    refine ⟨a, b, c, e, (legs_iff ?_ ?_ ?_ ?_ ?_).1 f⟩
    · exact_mod_cast a.trans b
    · positivity
    · exact_mod_cast b
    · positivity
    · exact_mod_cast e

theorem le_legMax {d x y : ℕ} (h : LegPair d x y) : x + y ≤ legMax d := by
  classical
  rw [legPair_iff] at h
  unfold legMax
  refine Finset.le_sup (f := fun z : ℕ × ℕ => z.1 + z.2) (b := (x, y)) ?_
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

theorem legMax_le {d s : ℕ} (h : ∀ x y, LegPair d x y → x + y ≤ s) : legMax d ≤ s := by
  classical
  unfold legMax
  refine Finset.sup_le fun z hz => ?_
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hz
  exact h _ _ (legPair_iff.2 ⟨hz.1.1, hz.1.2, hz.2⟩)

theorem LegPair.sum_le {d x y : ℕ} (h : LegPair d x y) : x + y ≤ ⌊alpha * d⌋₊ := by
  apply Nat.le_floor
  push_cast
  exact legs_sum_le (by positivity) (by positivity) (by positivity) h.2.2.2.2

theorem LegPair.mono {d x y x' y' : ℕ} (h : LegPair d x y) (hx : 1 ≤ x') (hy : 1 ≤ y')
    (hx' : x' ≤ x) (hy' : y' ≤ y) : LegPair d x' y' := by
  obtain ⟨a, b, c, e, f⟩ := h
  refine ⟨hx, hx'.trans b, hy, hy'.trans e, le_trans ?_ f⟩
  have h1 : (x' : ℝ) ≤ x := by exact_mod_cast hx'
  have h2 : (y' : ℝ) ≤ y := by exact_mod_cast hy'
  gcongr

theorem legPair_even {d m : ℕ} (hm : 1 ≤ m) (h : 2 * m ≤ ⌊alpha * d⌋₊) : LegPair d m m := by
  have hf : ((2 * m : ℕ) : ℝ) ≤ alpha * d :=
    (Nat.cast_le.2 h).trans (Nat.floor_le (mul_nonneg alpha_pos.le d.cast_nonneg))
  push_cast at hf
  rw [← sum_le_iff (by positivity) (by positivity)] at hf
  have e := legs_form m m
  have h3 := sqrt3_bounds.1
  norm_num at h3
  have hq : (m : ℝ) ^ 2 + (m : ℝ) ^ 2 + √3 * (m * m) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hmd : (m : ℝ) ≤ d := by
    rw [← sq_le_sq₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ √3) (sq_nonneg (m : ℝ)), sq_nonneg (m : ℝ)]
  exact ⟨hm, by exact_mod_cast hmd, hm, by exact_mod_cast hmd, hq⟩

theorem two_le_floor {d : ℕ} (hd : 2 ≤ d) : d ≤ ⌊alpha * d⌋₊ := by
  apply Nat.le_floor
  have ha := alpha_bounds.1
  norm_num at ha
  have : (0 : ℝ) ≤ d := d.cast_nonneg
  nlinarith

/-- For `d ≥ 2` outside the exceptional set the largest leg sum is `⌊α d⌋`. -/
theorem legMax_of_notMem {d : ℕ} (hd : 2 ≤ d) (h : d ∉ exceptional) :
    legMax d = ⌊alpha * d⌋₊ := by
  refine le_antisymm (legMax_le fun x y h => h.sum_le) ?_
  have h2 := two_le_floor hd
  rcases Nat.even_or_odd' ⌊alpha * d⌋₊ with ⟨m, hm | hm⟩
  · have := le_legMax (legPair_even (d := d) (m := m) (by omega) hm.ge)
    omega
  · rw [exceptional_iff] at h
    push Not at h
    have h3 := h m hm
    have hs := sqrt3_bounds.1
    norm_num at hs
    have hmd : (m + 1 : ℝ) ≤ d := by
      rw [← sq_le_sq₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ √3 * (m * (m + 1)) := by positivity
      nlinarith [sq_nonneg (m : ℝ)]
    have hmd' : m + 1 ≤ d := by exact_mod_cast hmd
    have : LegPair d m (m + 1) := by
      refine ⟨by omega, by omega, by omega, hmd', ?_⟩
      push_cast; exact h3
    have := le_legMax this
    omega

/-- On the exceptional set no feasible pair of legs has sum `⌊α d⌋`. -/
theorem no_legPair_of_mem {d x y : ℕ} (h : d ∈ exceptional) (hp : LegPair d x y) :
    x + y ≠ ⌊alpha * d⌋₊ := by
  rw [exceptional_iff] at h
  obtain ⟨m, hm, h⟩ := h
  rw [hm]
  intro hs
  have hlt := hp.2.2.2.2
  have e1 := legs_form x y
  have e2 := legs_form m (m + 1)
  have hs' : (x + y : ℝ) = 2 * m + 1 := by exact_mod_cast hs
  have hne : 1 ≤ ((x : ℝ) - y) ^ 2 := by
    have : 1 ≤ ((x : ℤ) - y) ^ 2 := by
      have : (x : ℤ) - y ≠ 0 := by omega
      have := sq_nonneg ((x : ℤ) - y)
      have : ((x : ℤ) - y) ^ 2 ≠ 0 := by positivity
      omega
    exact_mod_cast this
  have h3 : 0 < 2 - √3 := by have := sqrt3_bounds.2; norm_num at this; linarith
  rw [hs'] at e1
  nlinarith [mul_le_mul_of_nonneg_left hne h3.le]

/-- On the exceptional set the largest leg sum is `⌊α d⌋ - 1`. -/
theorem legMax_of_mem {d : ℕ} (h : d ∈ exceptional) : legMax d + 1 = ⌊alpha * d⌋₊ := by
  have h0 := h
  rw [exceptional_iff] at h
  obtain ⟨m, hm, h⟩ := h
  have hd := (exceptional_facts hm h).1
  have h2 := two_le_floor (by omega : 2 ≤ d)
  have h1 := le_legMax (legPair_even (d := d) (m := m) (by omega) (by omega))
  have h3 : legMax d ≤ 2 * m := legMax_le fun x y hp => by
    have := hp.sum_le
    have := no_legPair_of_mem h0 hp
    omega
  omega

end EastHendriksenParkTetrahedra
