/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EastHendriksenParkTetrahedra.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Six lengths and the Cayley-Menger polynomial

`cm` is one half of the bordered Cayley-Menger determinant in the squared edge
lengths. Six positive reals are the edge lengths of a nondegenerate
tetrahedron exactly when one face satisfies the strict triangle inequalities
and `cm` is positive.
-/

@[expose] public section

namespace EastHendriksenParkTetrahedra

/-- The Cayley-Menger polynomial in the squared lengths; `(a₁, a₂)`,
`(b₁, b₂)`, `(c₁, c₂)` are the pairs of opposite edges. -/
def cm {R : Type*} [CommRing R] (a₁ a₂ b₁ b₂ c₁ c₂ : R) : R :=
  a₁ * a₂ * (b₁ + b₂ + c₁ + c₂ - a₁ - a₂)
    + b₁ * b₂ * (a₁ + a₂ + c₁ + c₂ - b₁ - b₂)
    + c₁ * c₂ * (a₁ + a₂ + b₁ + b₂ - c₁ - c₂)
    - (a₁ * b₁ * c₂ + a₁ * c₁ * b₂ + b₁ * c₁ * a₂ + c₂ * b₂ * a₂)

/-- The strict triangle inequalities. -/
def Tri (a b c : ℝ) : Prop := a < b + c ∧ b < a + c ∧ c < a + b

theorem dist_sq_eq (u v : E3) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]

/-- The determinant of the three edge vectors at vertex `0`. -/
def vdet (p : Fin 4 → E3) : ℝ :=
  (p 1 0 - p 0 0) * ((p 2 1 - p 0 1) * (p 3 2 - p 0 2)
      - (p 2 2 - p 0 2) * (p 3 1 - p 0 1))
    - (p 1 1 - p 0 1) * ((p 2 0 - p 0 0) * (p 3 2 - p 0 2)
      - (p 2 2 - p 0 2) * (p 3 0 - p 0 0))
    + (p 1 2 - p 0 2) * ((p 2 0 - p 0 0) * (p 3 1 - p 0 1)
      - (p 2 1 - p 0 1) * (p 3 0 - p 0 0))

theorem affineIndependent_iff_vdet (p : Fin 4 → E3) :
    AffineIndependent ℝ p ↔ vdet p ≠ 0 := by
  rw [affineIndependent_iff_of_fintype]
  constructor
  · intro h h0
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      !![p 1 0 - p 0 0, p 2 0 - p 0 0, p 3 0 - p 0 0;
         p 1 1 - p 0 1, p 2 1 - p 0 1, p 3 1 - p 0 1;
         p 1 2 - p 0 2, p 2 2 - p 0 2, p 3 2 - p 0 2]
    have hM : M.det = 0 := by
      rw [Matrix.det_fin_three]
      simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      unfold vdet at h0
      linear_combination h0
    obtain ⟨w, hw, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hM
    have e0 := congrFun hMw 0
    have e1 := congrFun hMw 1
    have e2 := congrFun hMw 2
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at e0 e1 e2
    have key := h ![-(w 0 + w 1 + w 2), w 0, w 1, w 2]
      (by simp [Fin.sum_univ_four]; ring) (by
        rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _
          (by simp [Fin.sum_univ_four]; ring) (p 0),
          Finset.weightedVSubOfPoint_apply]
        ext i
        fin_cases i
        · simp [Fin.sum_univ_four]
          linear_combination e0
        · simp [Fin.sum_univ_four]
          linear_combination e1
        · simp [Fin.sum_univ_four]
          linear_combination e2)
    apply hw
    ext i
    fin_cases i
    · simpa using key 1
    · simpa using key 2
    · simpa using key 3
  · intro h w hw hv
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw
      (p 0), Finset.weightedVSubOfPoint_apply] at hv
    have e0 := congrArg (fun v : E3 => v 0) hv
    have e1 := congrArg (fun v : E3 => v 1) hv
    have e2 := congrArg (fun v : E3 => v 2) hv
    simp [Fin.sum_univ_four] at e0 e1 e2
    rw [Fin.sum_univ_four] at hw
    have h1 : w 1 * vdet p = 0 := by
      unfold vdet
      linear_combination
        ((p 2 1 - p 0 1) * (p 3 2 - p 0 2) - (p 2 2 - p 0 2) * (p 3 1 - p 0 1)) * e0
        - ((p 2 0 - p 0 0) * (p 3 2 - p 0 2) - (p 2 2 - p 0 2) * (p 3 0 - p 0 0)) * e1
        + ((p 2 0 - p 0 0) * (p 3 1 - p 0 1) - (p 2 1 - p 0 1) * (p 3 0 - p 0 0)) * e2
    have h2 : w 2 * vdet p = 0 := by
      unfold vdet
      linear_combination
        -((p 1 1 - p 0 1) * (p 3 2 - p 0 2) - (p 1 2 - p 0 2) * (p 3 1 - p 0 1)) * e0
        + ((p 1 0 - p 0 0) * (p 3 2 - p 0 2) - (p 1 2 - p 0 2) * (p 3 0 - p 0 0)) * e1
        - ((p 1 0 - p 0 0) * (p 3 1 - p 0 1) - (p 1 1 - p 0 1) * (p 3 0 - p 0 0)) * e2
    have h3 : w 3 * vdet p = 0 := by
      unfold vdet
      linear_combination
        ((p 1 1 - p 0 1) * (p 2 2 - p 0 2) - (p 1 2 - p 0 2) * (p 2 1 - p 0 1)) * e0
        - ((p 1 0 - p 0 0) * (p 2 2 - p 0 2) - (p 1 2 - p 0 2) * (p 2 0 - p 0 0)) * e1
        + ((p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)) * e2
    have w1 := (mul_eq_zero.1 h1).resolve_right h
    have w2 := (mul_eq_zero.1 h2).resolve_right h
    have w3 := (mul_eq_zero.1 h3).resolve_right h
    intro i
    fin_cases i
    · simp only [w1, w2, w3] at hw
      simpa using hw
    · exact w1
    · exact w2
    · exact w3

theorem cm_poly (u0 u1 u2 v0 v1 v2 t0 t1 t2 : ℝ) :
    cm (u0 ^ 2 + u1 ^ 2 + u2 ^ 2)
      ((v0 - t0) ^ 2 + (v1 - t1) ^ 2 + (v2 - t2) ^ 2)
      (v0 ^ 2 + v1 ^ 2 + v2 ^ 2)
      ((u0 - t0) ^ 2 + (u1 - t1) ^ 2 + (u2 - t2) ^ 2)
      (t0 ^ 2 + t1 ^ 2 + t2 ^ 2)
      ((u0 - v0) ^ 2 + (u1 - v1) ^ 2 + (u2 - v2) ^ 2)
      = 4 * (u0 * (v1 * t2 - v2 * t1) - u1 * (v0 * t2 - v2 * t0)
        + u2 * (v0 * t1 - v1 * t0)) ^ 2 := by
  unfold cm
  ring

/-- The Cayley-Menger polynomial of a quadruple is `4 det²`. -/
theorem cm_eq_vdet (p : Fin 4 → E3) :
    cm (dist (p 0) (p 1) ^ 2) (dist (p 2) (p 3) ^ 2)
      (dist (p 0) (p 2) ^ 2) (dist (p 1) (p 3) ^ 2)
      (dist (p 0) (p 3) ^ 2) (dist (p 1) (p 2) ^ 2) = 4 * vdet p ^ 2 := by
  have h := cm_poly (p 1 0 - p 0 0) (p 1 1 - p 0 1) (p 1 2 - p 0 2)
    (p 2 0 - p 0 0) (p 2 1 - p 0 1) (p 2 2 - p 0 2)
    (p 3 0 - p 0 0) (p 3 1 - p 0 1) (p 3 2 - p 0 2)
  unfold vdet
  rw [← h]
  simp only [dist_sq_eq]
  congr 1 <;> ring

/-- Planar coordinates for a strict face `012` and a candidate projection
`(p, q)` of vertex `3`. The last identity determines the squared height
`x03 ^ 2 - p ^ 2 - q ^ 2` required for a realization, which can be negative for
inconsistent data. -/
theorem exists_frame {x01 x23 x02 x13 x03 x12 : ℝ} (h01 : 0 < x01)
    (h02 : 0 < x02) (h12 : 0 < x12) (ht : Tri x01 x02 x12) :
    ∃ y z p q : ℝ, 0 < z ∧ y ^ 2 + z ^ 2 = x02 ^ 2
      ∧ (x01 - y) ^ 2 + z ^ 2 = x12 ^ 2
      ∧ 2 * x01 * p = x01 ^ 2 + x03 ^ 2 - x13 ^ 2
      ∧ 2 * (y * p + z * q) = x02 ^ 2 + x03 ^ 2 - x23 ^ 2
      ∧ 4 * x01 ^ 2 * z ^ 2 * (x03 ^ 2 - p ^ 2 - q ^ 2)
        = cm (x01 ^ 2) (x23 ^ 2) (x02 ^ 2) (x13 ^ 2) (x03 ^ 2) (x12 ^ 2) := by
  obtain ⟨t1, t2, t3⟩ := ht
  have hne : x01 ≠ 0 := h01.ne'
  obtain ⟨y, hy⟩ : ∃ y, 2 * x01 * y = x01 ^ 2 + x02 ^ 2 - x12 ^ 2 :=
    ⟨(x01 ^ 2 + x02 ^ 2 - x12 ^ 2) / (2 * x01), by field_simp⟩
  have hz0 : 0 < x02 ^ 2 - y ^ 2 := by
    have e : 4 * x01 ^ 2 * (x02 ^ 2 - y ^ 2)
        = ((x01 + x02 + x12) * (x01 + x02 - x12))
          * ((x12 + x01 - x02) * (x12 + x02 - x01)) := by
      linear_combination -(2 * x01 * y + (x01 ^ 2 + x02 ^ 2 - x12 ^ 2)) * hy
    have p1 : 0 < x01 + x02 - x12 := by linarith
    have p2 : 0 < x12 + x01 - x02 := by linarith
    have p3 : 0 < x12 + x02 - x01 := by linarith
    have : 0 < 4 * x01 ^ 2 * (x02 ^ 2 - y ^ 2) := by rw [e]; positivity
    exact (mul_pos_iff_of_pos_left (by positivity)).1 this
  obtain ⟨z, hz, hz2⟩ : ∃ z, 0 < z ∧ z ^ 2 = x02 ^ 2 - y ^ 2 :=
    ⟨√(x02 ^ 2 - y ^ 2), Real.sqrt_pos.2 hz0, Real.sq_sqrt hz0.le⟩
  have hzne : z ≠ 0 := hz.ne'
  obtain ⟨p, hp⟩ : ∃ p, 2 * x01 * p = x01 ^ 2 + x03 ^ 2 - x13 ^ 2 :=
    ⟨(x01 ^ 2 + x03 ^ 2 - x13 ^ 2) / (2 * x01), by field_simp⟩
  obtain ⟨q, hq⟩ : ∃ q, 2 * (y * p + z * q) = x02 ^ 2 + x03 ^ 2 - x23 ^ 2 :=
    ⟨((x02 ^ 2 + x03 ^ 2 - x23 ^ 2) / 2 - y * p) / z, by field_simp; ring⟩
  refine ⟨y, z, p, q, hz, by linarith, by linear_combination hz2 - hy, hp, hq, ?_⟩
  set S := x02 ^ 2 + x03 ^ 2 - x23 ^ 2 with hS
  set P := x01 ^ 2 + x03 ^ 2 - x13 ^ 2 with hP
  set Y := x01 ^ 2 + x02 ^ 2 - x12 ^ 2 with hY
  have e1 : 4 * x01 ^ 2 * z ^ 2 = 4 * x01 ^ 2 * x02 ^ 2 - Y ^ 2 := by
    rw [hz2]; linear_combination -(2 * x01 * y + Y) * hy
  have e2 : 4 * x01 ^ 2 * z ^ 2 * p ^ 2 = z ^ 2 * P ^ 2 := by
    linear_combination z ^ 2 * (2 * x01 * p + P) * hp
  have e3 : 2 * x01 * z * q = x01 * S - y * P := by
    linear_combination x01 * hq - y * hp
  have e4 : 4 * x01 ^ 2 * z ^ 2 * q ^ 2 = (x01 * S - y * P) ^ 2 := by
    rw [← e3]; ring
  have e5 : 4 * x01 ^ 2 * z ^ 2 * (x03 ^ 2 - p ^ 2 - q ^ 2)
      = (4 * x01 ^ 2 * x02 ^ 2 - Y ^ 2) * x03 ^ 2 - x02 ^ 2 * P ^ 2
        - x01 ^ 2 * S ^ 2 + S * Y * P := by
    linear_combination x03 ^ 2 * e1 - e2 - e4 - P ^ 2 * hz2 + S * P * hy
  rw [e5, hS, hP, hY]
  unfold cm
  ring

/-- Two vectors at a vertex of a nondegenerate tetrahedron span a strict
triangle. -/
theorem tri_of_vdet {p : Fin 4 → E3} (h : vdet p ≠ 0) :
    Tri (dist (p 0) (p 1)) (dist (p 0) (p 2)) (dist (p 1) (p 2)) := by
  set a := dist (p 0) (p 1) with ha
  set b := dist (p 0) (p 2) with hb
  set c := dist (p 1) (p 2) with hc
  have a0 : 0 ≤ a := dist_nonneg
  have b0 : 0 ≤ b := dist_nonneg
  have c0 : 0 ≤ c := dist_nonneg
  have key : 0 < 4 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2 - c ^ 2) ^ 2 := by
    rw [ha, hb, hc]
    simp only [dist_sq_eq]
    have e : 4 * ((p 0 0 - p 1 0) ^ 2 + (p 0 1 - p 1 1) ^ 2 + (p 0 2 - p 1 2) ^ 2)
          * ((p 0 0 - p 2 0) ^ 2 + (p 0 1 - p 2 1) ^ 2 + (p 0 2 - p 2 2) ^ 2)
        - ((p 0 0 - p 1 0) ^ 2 + (p 0 1 - p 1 1) ^ 2 + (p 0 2 - p 1 2) ^ 2
          + ((p 0 0 - p 2 0) ^ 2 + (p 0 1 - p 2 1) ^ 2 + (p 0 2 - p 2 2) ^ 2)
          - ((p 1 0 - p 2 0) ^ 2 + (p 1 1 - p 2 1) ^ 2 + (p 1 2 - p 2 2) ^ 2)) ^ 2
        = 4 * (((p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)) ^ 2
          + ((p 1 0 - p 0 0) * (p 2 2 - p 0 2) - (p 1 2 - p 0 2) * (p 2 0 - p 0 0)) ^ 2
          + ((p 1 1 - p 0 1) * (p 2 2 - p 0 2) - (p 1 2 - p 0 2) * (p 2 1 - p 0 1)) ^ 2) := by
      ring
    rw [e]
    by_contra hneg
    push Not at hneg
    have s1 := sq_nonneg ((p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0))
    have s2 := sq_nonneg ((p 1 0 - p 0 0) * (p 2 2 - p 0 2) - (p 1 2 - p 0 2) * (p 2 0 - p 0 0))
    have s3 := sq_nonneg ((p 1 1 - p 0 1) * (p 2 2 - p 0 2) - (p 1 2 - p 0 2) * (p 2 1 - p 0 1))
    have z1 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm (by linarith) s1)
    have z2 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm (by linarith) s2)
    have z3 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm (by linarith) s3)
    apply h
    unfold vdet
    linear_combination (p 3 2 - p 0 2) * z1 - (p 3 1 - p 0 1) * z2 + (p 3 0 - p 0 0) * z3
  have f : 4 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2 - c ^ 2) ^ 2
      = ((a + b + c) * (a + b - c)) * ((c + a - b) * (c + b - a)) := by ring
  rw [f] at key
  refine ⟨?_, ?_, ?_⟩
  · by_contra hn
    push Not at hn
    have : ((a + b + c) * (a + b - c)) * ((c + a - b) * (c + b - a)) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos
      · exact mul_nonneg (by linarith) (by linarith)
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  · by_contra hn
    push Not at hn
    have : ((a + b + c) * (a + b - c)) * ((c + a - b) * (c + b - a)) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos
      · exact mul_nonneg (by linarith) (by linarith)
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  · by_contra hn
    push Not at hn
    have : ((a + b + c) * (a + b - c)) * ((c + a - b) * (c + b - a)) ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
    linarith

/-- Six positive reals are the edge lengths of a nondegenerate tetrahedron. -/
def Realizable (x01 x23 x02 x13 x03 x12 : ℝ) : Prop :=
  ∃ p : Fin 4 → E3, AffineIndependent ℝ p ∧ dist (p 0) (p 1) = x01
    ∧ dist (p 2) (p 3) = x23 ∧ dist (p 0) (p 2) = x02
    ∧ dist (p 1) (p 3) = x13 ∧ dist (p 0) (p 3) = x03
    ∧ dist (p 1) (p 2) = x12

/-- Realizability by a strict face and a positive Cayley-Menger value. -/
theorem realizable_iff {x01 x23 x02 x13 x03 x12 : ℝ} (h01 : 0 < x01)
    (h23 : 0 < x23) (h02 : 0 < x02) (h13 : 0 < x13) (h03 : 0 < x03)
    (h12 : 0 < x12) :
    Realizable x01 x23 x02 x13 x03 x12 ↔ Tri x01 x02 x12 ∧
      0 < cm (x01 ^ 2) (x23 ^ 2) (x02 ^ 2) (x13 ^ 2) (x03 ^ 2) (x12 ^ 2) := by
  constructor
  · rintro ⟨p, hp, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [affineIndependent_iff_vdet] at hp
    refine ⟨tri_of_vdet hp, ?_⟩
    rw [cm_eq_vdet]
    positivity
  · rintro ⟨ht, hc⟩
    obtain ⟨y, z, p, q, hz, e1, e2, e3, e4, e5⟩ :=
      exists_frame (x23 := x23) (x13 := x13) (x03 := x03) h01 h02 h12 ht
    have hr0 : 0 < x03 ^ 2 - p ^ 2 - q ^ 2 := by
      rw [← e5] at hc
      exact (mul_pos_iff_of_pos_left (by positivity)).1 hc
    obtain ⟨r, hr, hr2⟩ : ∃ r, 0 < r ∧ r ^ 2 = x03 ^ 2 - p ^ 2 - q ^ 2 :=
      ⟨_, Real.sqrt_pos.2 hr0, Real.sq_sqrt hr0.le⟩
    refine ⟨![!₂[0, 0, 0], !₂[x01, 0, 0], !₂[y, z, 0], !₂[p, q, r]], ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [affineIndependent_iff_vdet]
      simp [vdet, h01.ne', hz.ne', hr.ne']
    all_goals
      rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_eq]
      simp
      try linarith

end EastHendriksenParkTetrahedra
