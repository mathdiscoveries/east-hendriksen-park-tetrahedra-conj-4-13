/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EastHendriksenParkTetrahedra.Embed
public import EastHendriksenParkTetrahedra.Rhombus
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Deformation to crossing unit segments

Six positive lengths at most one, with sum above five and nonpositive
Cayley-Menger value, can be increased (some may stay the same) to the distances
of four coplanar points with two crossing segments of length one.
-/

@[expose] public section

namespace EastHendriksenParkTetrahedra

/-- The six distances of a quadruple, opposite pairs side by side. -/
noncomputable def len (p : Fin 4 → E3) : Fin 6 → ℝ :=
  ![dist (p 0) (p 1), dist (p 2) (p 3), dist (p 0) (p 2), dist (p 1) (p 3),
    dist (p 0) (p 3), dist (p 1) (p 2)]

/-- The Cayley-Menger polynomial of six lengths. -/
def cm6 (x : Fin 6 → ℝ) : ℝ :=
  cm (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2) (x 3 ^ 2) (x 4 ^ 2) (x 5 ^ 2)

/-- The segments `[A, C]` and `[B, D]` meet. -/
def Cross (A C B D : E3) : Prop :=
  ∃ l m : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ m ∧ m ≤ 1 ∧ A + l • (C - A) = B + m • (D - B)

theorem cross_sides {A C B D : E3} {l m : ℝ} (h : A + l • (C - A) = B + m • (D - B)) :
    dist A B = s₁ (C - A) (D - B) l m ∧ dist C B = s₂ (C - A) (D - B) l m ∧
      dist C D = s₃ (C - A) (D - B) l m ∧ dist A D = s₄ (C - A) (D - B) l m := by
  have h' : B = A + l • (C - A) - m • (D - B) := by rw [h]; module
  unfold s₁ s₂ s₃ s₄
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dist_comm, dist_eq_norm]; congr 1
    calc B - A = (A + l • (C - A) - m • (D - B)) - A := by rw [← h']
      _ = _ := by module
  · rw [dist_eq_norm]; congr 1
    calc C - B = C - (A + l • (C - A) - m • (D - B)) := by rw [← h']
      _ = _ := by module
  · rw [dist_eq_norm]; congr 1
    calc C - D = (C - B) - (D - B) := by module
      _ = (C - (A + l • (C - A) - m • (D - B))) - (D - B) := by rw [← h']
      _ = _ := by module
  · rw [dist_comm, dist_eq_norm]; congr 1
    calc D - A = (D - B) + (B - A) := by module
      _ = (D - B) + ((A + l • (C - A) - m • (D - B)) - A) := by rw [← h']
      _ = _ := by module

theorem cross_dist {A C B D : E3} {l m : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) (hm : 0 ≤ m)
    (hm' : m ≤ 1) (h : A + l • (C - A) = B + m • (D - B)) :
    ∃ O : E3, dist A O + dist O C = dist A C ∧ dist B O + dist O D = dist B D := by
  refine ⟨A + l • (C - A), ?_, ?_⟩
  · have e1 : dist A (A + l • (C - A)) = l * dist A C := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl,
        dist_comm A C, dist_eq_norm]
    have e2 : dist (A + l • (C - A)) C = (1 - l) * dist A C := by
      rw [dist_comm, dist_eq_norm, dist_comm A C, dist_eq_norm,
        ← Real.norm_of_nonneg (by linarith : 0 ≤ 1 - l), ← norm_smul]
      congr 1; module
    rw [e1, e2]; ring
  · rw [h]
    have e1 : dist B (B + m • (D - B)) = m * dist B D := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hm,
        dist_comm B D, dist_eq_norm]
    have e2 : dist (B + m • (D - B)) D = (1 - m) * dist B D := by
      rw [dist_comm, dist_eq_norm, dist_comm B D, dist_eq_norm,
        ← Real.norm_of_nonneg (by linarith : 0 ≤ 1 - m), ← norm_smul]
      congr 1; module
    rw [e1, e2]; ring

/-- The diagonals are together at least as long as two opposite sides. -/
theorem cross_diag {A C B D : E3} (h : Cross A C B D) :
    dist A B + dist C D ≤ dist A C + dist B D ∧
      dist A D + dist C B ≤ dist A C + dist B D := by
  obtain ⟨l, m, a, b, c, d, e⟩ := h
  obtain ⟨O, h1, h2⟩ := cross_dist a b c d e
  have t1 := dist_triangle A O B
  have t2 := dist_triangle C O D
  have t3 := dist_triangle A O D
  have t4 := dist_triangle C O B
  rw [dist_comm O B] at t1 t4
  rw [dist_comm C O] at t2 t4
  constructor <;> linarith

/-- Raising both crossing segments to length one makes the Cayley-Menger value
nonpositive. -/
theorem cm_raise {A C B D : E3} (h : Cross A C B D) (h1 : dist A C ≤ 1)
    (h2 : dist B D ≤ 1) :
    cm (1 ^ 2) (1 ^ 2) (dist A B ^ 2) (dist C D ^ 2) (dist A D ^ 2) (dist C B ^ 2) ≤ 0 := by
  obtain ⟨l, m, a, b, c, d, e⟩ := h
  obtain ⟨q1, q2, q3, q4⟩ := cross_sides e
  rw [q1, q2, q3, q4]
  unfold s₁ s₂ s₃ s₄
  rw [norm_comb_sq, norm_comb_sq, norm_comb_sq', norm_comb_sq']
  have eE : ‖C - A‖ = dist A C := by rw [dist_comm, dist_eq_norm]
  have eF : ‖D - B‖ = dist B D := by rw [dist_comm, dist_eq_norm]
  rw [eE, eF]
  have hG := abs_real_inner_le_norm (C - A) (D - B)
  rw [eE, eF] at hG
  set G : ℝ := inner ℝ (C - A) (D - B)
  have x0 : 0 ≤ dist A C := dist_nonneg
  have y0 : 0 ≤ dist B D := dist_nonneg
  set x := dist A C
  set y := dist B D
  have hs : 0 ≤ 1 - x ^ 2 := by nlinarith
  have ht : 0 ≤ 1 - y ^ 2 := by nlinarith
  have hD : 0 ≤ x ^ 2 * y ^ 2 - G ^ 2 := by
    rw [← sq_abs G]; nlinarith [abs_nonneg G, mul_nonneg x0 y0]
  have l0 : 0 ≤ l * (1 - l) := mul_nonneg a (by linarith)
  have m0 : 0 ≤ m * (1 - m) := mul_nonneg c (by linarith)
  have cr : -(G * (1 - 2 * l) * (1 - 2 * m)) ≤ x * y := by
    have b1 : |(1 - 2 * l)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have b2 : |(1 - 2 * m)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    calc -(G * (1 - 2 * l) * (1 - 2 * m)) ≤ |G * (1 - 2 * l) * (1 - 2 * m)| := neg_le_abs _
      _ = |G| * |1 - 2 * l| * |1 - 2 * m| := by rw [abs_mul, abs_mul]
      _ ≤ |G| * 1 * 1 := by gcongr
      _ ≤ x * y := by linarith
  have st := mul_nonneg hs ht
  have k1 : 0 ≤ (1 - x ^ 2) * (l * (1 - l) * (x ^ 2 * y ^ 2 - G ^ 2)) :=
    mul_nonneg hs (mul_nonneg l0 hD)
  have k2 : 0 ≤ (1 - y ^ 2) * (m * (1 - m) * (x ^ 2 * y ^ 2 - G ^ 2)) :=
    mul_nonneg ht (mul_nonneg m0 hD)
  have k3 : 0 ≤ (1 - x ^ 2) * (1 - y ^ 2) * (x * y + G * (1 - 2 * l) * (1 - 2 * m)) :=
    mul_nonneg st (by linarith)
  have k4 : 0 ≤ (1 - x ^ 2) * (1 - y ^ 2) * (l * (1 - l) * x ^ 2 + m * (1 - m) * y ^ 2) :=
    mul_nonneg st (by positivity)
  have k5 := sq_nonneg (y * (1 - x ^ 2) - x * (1 - y ^ 2))
  have k6 : 0 ≤ (1 - x ^ 2) * (1 - y ^ 2) * ((1 - x ^ 2) + (1 - y ^ 2)) :=
    mul_nonneg st (by linarith)
  have id : cm (1 ^ 2) (1 ^ 2) (l ^ 2 * x ^ 2 - 2 * (l * m) * G + m ^ 2 * y ^ 2)
      ((1 - l) ^ 2 * x ^ 2 - 2 * ((1 - l) * (1 - m)) * G + (1 - m) ^ 2 * y ^ 2)
      (l ^ 2 * x ^ 2 + 2 * (l * (1 - m)) * G + (1 - m) ^ 2 * y ^ 2)
      ((1 - l) ^ 2 * x ^ 2 + 2 * ((1 - l) * m) * G + m ^ 2 * y ^ 2)
      = -(4 * ((1 - x ^ 2) * (l * (1 - l) * (x ^ 2 * y ^ 2 - G ^ 2)))
        + 4 * ((1 - y ^ 2) * (m * (1 - m) * (x ^ 2 * y ^ 2 - G ^ 2)))
        + 2 * ((1 - x ^ 2) * (1 - y ^ 2) * (x * y + G * (1 - 2 * l) * (1 - 2 * m)))
        + 4 * ((1 - x ^ 2) * (1 - y ^ 2) * (l * (1 - l) * x ^ 2 + m * (1 - m) * y ^ 2))
        + (y * (1 - x ^ 2) - x * (1 - y ^ 2)) ^ 2
        + (1 - x ^ 2) * (1 - y ^ 2) * ((1 - x ^ 2) + (1 - y ^ 2))) := by
    unfold cm; ring
  rw [id]; linarith

theorem continuous_cm6 : Continuous cm6 := by
  unfold cm6 cm; fun_prop

/-- Move all lengths towards one until the Cayley-Menger value vanishes. -/
theorem exists_path {x : Fin 6 → ℝ} (hx1 : ∀ i, x i ≤ 1) (hc : cm6 x ≤ 0) :
    ∃ y : Fin 6 → ℝ, (∀ i, x i ≤ y i ∧ y i ≤ 1) ∧ cm6 y = 0 := by
  let γ : ℝ → Fin 6 → ℝ := fun t i => x i + t * (1 - x i)
  have hγ : Continuous fun t => cm6 (γ t) := continuous_cm6.comp (by fun_prop)
  have h0 : cm6 (γ 0) ≤ 0 := by simpa [γ] using hc
  have h1 : 0 ≤ cm6 (γ 1) := by simp [γ, cm6, cm]; norm_num
  obtain ⟨t, ⟨t0, t1⟩, ht⟩ := intermediate_value_Icc (zero_le_one' ℝ) hγ.continuousOn ⟨h0, h1⟩
  refine ⟨γ t, fun i => ?_, ht⟩
  have := hx1 i
  simp only [γ]
  constructor <;> nlinarith

theorem sum_six (x : Fin 6 → ℝ) : ∑ i, x i = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := by
  simp [Fin.sum_univ_six]

/-- Lengths with a large sum and vanishing Cayley-Menger value are the
distances of four coplanar points. -/
theorem exists_planar {y : Fin 6 → ℝ} (hy0 : ∀ i, 0 < y i) (hy1 : ∀ i, y i ≤ 1)
    (hs : 5 < ∑ i, y i) (hc : cm6 y = 0) :
    ∃ p : Fin 4 → E3, len p = y ∧ ¬ AffineIndependent ℝ p := by
  rw [sum_six] at hs
  have a0 := hy1 0
  have a1 := hy1 1
  have a2 := hy1 2
  have a3 := hy1 3
  have a4 := hy1 4
  have a5 := hy1 5
  have ht : Tri (y 0) (y 2) (y 5) := ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨u, z, p, q, hz, e1, e2, e3, e4, e5⟩ :=
    exists_frame (x23 := y 1) (x13 := y 3) (x03 := y 4) (hy0 0) (hy0 2) (hy0 5) ht
  have hr : y 4 ^ 2 = p ^ 2 + q ^ 2 := by
    rw [show cm (y 0 ^ 2) (y 1 ^ 2) (y 2 ^ 2) (y 3 ^ 2) (y 4 ^ 2) (y 5 ^ 2) = 0 from hc] at e5
    have : 4 * y 0 ^ 2 * z ^ 2 ≠ 0 := by have := hy0 0; positivity
    have := (mul_eq_zero.1 e5).resolve_left this
    linarith
  refine ⟨![!₂[0, 0, 0], !₂[y 0, 0, 0], !₂[u, z, 0], !₂[p, q, 0]], ?_, ?_⟩
  · have key : ∀ (a b : E3) (i : Fin 6), (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2
        = y i ^ 2 → dist a b = y i := by
      intro a b i h
      rw [← sq_eq_sq₀ dist_nonneg (hy0 i).le, dist_sq_eq, h]
    ext i
    fin_cases i
    · exact key _ _ 0 (by simp)
    · exact key _ _ 1 (by simp; linarith)
    · exact key _ _ 2 (by simp; linarith)
    · exact key _ _ 3 (by simp; linarith)
    · exact key _ _ 4 (by simp; linarith)
    · exact key _ _ 5 (by simp; linarith)
  · rw [affineIndependent_iff_vdet]
    simp [vdet]

/-- Four coplanar points: one is a convex combination of the others, or two
segments cross. -/
theorem planar_split {p : Fin 4 → E3} (h : ¬ AffineIndependent ℝ p) :
    ∃ σ : Equiv.Perm (Fin 4),
      (∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
        p (σ 0) = a • p (σ 1) + b • p (σ 2) + c • p (σ 3)) ∨
      Cross (p (σ 0)) (p (σ 1)) (p (σ 2)) (p (σ 3)) := by
  rw [affineIndependent_iff] at h
  push Not at h
  obtain ⟨s, w', hw0', hwp', i, his, hi⟩ := h
  -- extend the weights by zero
  let w : Fin 4 → ℝ := fun j => if j ∈ s then w' j else 0
  have hw0 : ∑ j, w j = 0 := by
    rw [← hw0']; simp [w, Finset.sum_ite_mem]
  have hwp : ∑ j, w j • p j = 0 := by
    rw [← hwp']; simp [w, ite_smul, Finset.sum_ite_mem]
  have hwi : w i ≠ 0 := by simpa [w, his] using hi
  clear_value w
  clear hw0' hwp' hi his s w'
  let σ := Tuple.sort w
  have mono : Monotone (w ∘ σ) := Tuple.monotone_sort w
  have s0 : w (σ 0) + w (σ 1) + w (σ 2) + w (σ 3) = 0 := by
    rw [← Fin.sum_univ_four (fun j => w (σ j)), Equiv.sum_comp σ w, hw0]
  have sp : w (σ 0) • p (σ 0) + w (σ 1) • p (σ 1) + w (σ 2) • p (σ 2) + w (σ 3) • p (σ 3)
      = 0 := by
    rw [← Fin.sum_univ_four (fun j => w (σ j) • p (σ j)),
      Equiv.sum_comp σ (fun j => w j • p j), hwp]
  have m01 : w (σ 0) ≤ w (σ 1) := mono (by decide)
  have m12 : w (σ 1) ≤ w (σ 2) := mono (by decide)
  have m23 : w (σ 2) ≤ w (σ 3) := mono (by decide)
  have hne : ¬ (w (σ 0) = 0 ∧ w (σ 1) = 0 ∧ w (σ 2) = 0 ∧ w (σ 3) = 0) := by
    rintro ⟨h0, h1, h2, h3⟩
    apply hwi
    obtain ⟨j, rfl⟩ := σ.surjective i
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  generalize w (σ 0) = w0 at *
  generalize w (σ 1) = w1 at *
  generalize w (σ 2) = w2 at *
  generalize w (σ 3) = w3 at *
  rcases le_or_gt 0 w1 with hw1 | hw1
  · -- the first point is a convex combination
    have hneg : w0 < 0 := by
      rcases (show w0 ≤ 0 by linarith).lt_or_eq with h | h
      · exact h
      · exact absurd ⟨h, by linarith, by linarith, by linarith⟩ hne
    refine ⟨σ, Or.inl ⟨w1 / -w0, w2 / -w0, w3 / -w0, div_nonneg hw1 (by linarith),
      div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith), ?_, ?_⟩⟩
    · have : -w0 ≠ 0 := by linarith
      rw [← add_div, ← add_div, div_eq_one_iff_eq this]; linarith
    · have hz : w0 ≠ 0 := hneg.ne
      have e : p (σ 0) = (-w0)⁻¹ • ((-w0) • p (σ 0)) := by
        rw [smul_smul, inv_mul_cancel₀ (by simpa using hz), one_smul]
      have e2 : (-w0) • p (σ 0) = w1 • p (σ 1) + w2 • p (σ 2) + w3 • p (σ 3) := by
        rw [← sub_eq_zero, ← neg_eq_zero, ← sp]; module
      rw [e, e2, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      simp only [div_eq_inv_mul]
  rcases le_or_gt w2 0 with hw2 | hw2
  · have hpos : 0 < w3 := by linarith
    refine ⟨Fin.revPerm.trans σ, Or.inl ⟨-w2 / w3, -w1 / w3, -w0 / w3,
      div_nonneg (by linarith) hpos.le, div_nonneg (by linarith) hpos.le,
      div_nonneg (by linarith) hpos.le, ?_, ?_⟩⟩
    · field_simp; linarith
    · have r0 : (Fin.revPerm.trans σ) 0 = σ 3 := rfl
      have r1 : (Fin.revPerm.trans σ) 1 = σ 2 := rfl
      have r2 : (Fin.revPerm.trans σ) 2 = σ 1 := rfl
      have r3 : (Fin.revPerm.trans σ) 3 = σ 0 := rfl
      rw [r0, r1, r2, r3]
      have e : p (σ 3) = w3⁻¹ • (w3 • p (σ 3)) := by
        rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      have e2 : w3 • p (σ 3) = (-w2) • p (σ 2) + (-w1) • p (σ 1) + (-w0) • p (σ 0) := by
        rw [← sub_eq_zero, ← sp]; module
      rw [e, e2, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      simp only [div_eq_inv_mul]
  · -- two against two
    have hS : 0 < w2 + w3 := by linarith
    have hS' : w2 + w3 = -(w0 + w1) := by linarith
    refine ⟨σ, Or.inr ⟨-w1 / (w2 + w3), w3 / (w2 + w3), div_nonneg (by linarith) hS.le,
      by rw [div_le_one hS]; linarith, div_nonneg (by linarith) hS.le,
      by rw [div_le_one hS]; linarith, ?_⟩⟩
    have a1 : (w2 + w3) • (p (σ 0) + (-w1 / (w2 + w3)) • (p (σ 1) - p (σ 0)))
        = (-w0) • p (σ 0) + (-w1) • p (σ 1) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hS.ne', hS']; module
    have a2 : (w2 + w3) • (p (σ 2) + (w3 / (w2 + w3)) • (p (σ 3) - p (σ 2)))
        = w2 • p (σ 2) + w3 • p (σ 3) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hS.ne']; module
    apply smul_right_injective E3 hS.ne'
    simp only
    rw [a1, a2, ← sub_eq_zero, ← neg_eq_zero, ← sp]
    module

end EastHendriksenParkTetrahedra
