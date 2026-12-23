/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EastHendriksenParkTetrahedra.Path

/-!
# The real threshold

Six lengths at most `D` with sum above `(4 + α) D` are the edge lengths of a
nondegenerate tetrahedron, and four coplanar points with distances at most `D`
have distance sum at most `(4 + α) D`. The constant is attained.
-/

@[expose] public section

namespace EastHendriksenParkTetrahedra

theorem len_le_of_all {p q : Fin 4 → E3}
    (h : ∀ i j, dist (p i) (p j) ≤ dist (q i) (q j)) (i : Fin 6) : len p i ≤ len q i := by
  fin_cases i
  · exact h 0 1
  · exact h 2 3
  · exact h 0 2
  · exact h 1 3
  · exact h 0 3
  · exact h 1 2

theorem all_of_len {P : ℝ → ℝ → Prop} {p q : Fin 4 → E3} (h0 : P 0 0)
    (h : ∀ i, P (len p i) (len q i)) (i j : Fin 4) :
    P (dist (p i) (p j)) (dist (q i) (q j)) := by
  have a0 : P (dist (p 0) (p 1)) (dist (q 0) (q 1)) := h 0
  have a1 : P (dist (p 2) (p 3)) (dist (q 2) (q 3)) := h 1
  have a2 : P (dist (p 0) (p 2)) (dist (q 0) (q 2)) := h 2
  have a3 : P (dist (p 1) (p 3)) (dist (q 1) (q 3)) := h 3
  have a4 : P (dist (p 0) (p 3)) (dist (q 0) (q 3)) := h 4
  have a5 : P (dist (p 1) (p 2)) (dist (q 1) (q 2)) := h 5
  have b0 : P (dist (p 1) (p 0)) (dist (q 1) (q 0)) := by rwa [dist_comm (p 1), dist_comm (q 1)]
  have b1 : P (dist (p 3) (p 2)) (dist (q 3) (q 2)) := by rwa [dist_comm (p 3), dist_comm (q 3)]
  have b2 : P (dist (p 2) (p 0)) (dist (q 2) (q 0)) := by rwa [dist_comm (p 2), dist_comm (q 2)]
  have b3 : P (dist (p 3) (p 1)) (dist (q 3) (q 1)) := by rwa [dist_comm (p 3), dist_comm (q 3)]
  have b4 : P (dist (p 3) (p 0)) (dist (q 3) (q 0)) := by rwa [dist_comm (p 3), dist_comm (q 3)]
  have b5 : P (dist (p 2) (p 1)) (dist (q 2) (q 1)) := by rwa [dist_comm (p 2), dist_comm (q 2)]
  fin_cases i <;> fin_cases j <;>
    first
      | assumption
      | (simp only [dist_self]; exact h0)

theorem edgeSum_eq_len (p : Fin 4 → E3) : edgeSum p = ∑ i, len p i := by
  rw [sum_six]; simp only [len, edgeSum]; simp; ring

theorem edgeSum_double (p : Fin 4 → E3) : ∑ i, ∑ j, dist (p i) (p j) = 2 * edgeSum p := by
  simp only [Fin.sum_univ_four, dist_self, edgeSum]
  rw [dist_comm (p 1) (p 0), dist_comm (p 2) (p 0), dist_comm (p 3) (p 0),
    dist_comm (p 2) (p 1), dist_comm (p 3) (p 1), dist_comm (p 3) (p 2)]
  ring

theorem edgeSum_comp (p : Fin 4 → E3) (σ : Equiv.Perm (Fin 4)) :
    edgeSum (p ∘ σ) = edgeSum p := by
  have h : ∑ i, ∑ j, dist (p (σ i)) (p (σ j)) = ∑ i, ∑ j, dist (p i) (p j) := by
    rw [← Equiv.sum_comp σ fun i => ∑ j, dist (p i) (p j)]
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ fun j => dist (p (σ i)) (p j)
  have h1 := edgeSum_double p
  have h2 := edgeSum_double (p ∘ σ)
  simp only [Function.comp_apply] at h2
  linarith

/-- A point in the convex hull of the other three. -/
theorem edgeSum_le_five {p : Fin 4 → E3} (h1 : ∀ i j, dist (p i) (p j) ≤ 1)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1)
    (h : p 0 = a • p 1 + b • p 2 + c • p 3) : edgeSum p ≤ 5 := by
  have key : ∀ (X Y Z : E3) (s t : ℝ), 0 ≤ s → 0 ≤ t → dist Y X ≤ 1 → dist Z X ≤ 1 →
      p 0 - X = s • (Y - X) + t • (Z - X) → dist (p 0) X ≤ s + t := by
    intro X Y Z s t hs ht hY hZ e
    rw [dist_eq_norm, e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht, ← dist_eq_norm,
      ← dist_eq_norm]
    nlinarith
  have ea : a = 1 - b - c := by linarith
  have d1 := key (p 1) (p 2) (p 3) b c hb hc (h1 _ _) (h1 _ _) (by rw [h, ea]; module)
  have d2 := key (p 2) (p 1) (p 3) a c ha hc (h1 _ _) (h1 _ _) (by
    rw [h, show b = 1 - a - c by linarith]; module)
  have d3 := key (p 3) (p 1) (p 2) a b ha hb (h1 _ _) (h1 _ _) (by
    rw [h, show c = 1 - a - b by linarith]; module)
  have := h1 1 2
  have := h1 1 3
  have := h1 2 3
  unfold edgeSum; linarith

/-- Coplanar points with a large distance sum contain two crossing segments. -/
theorem exists_cross {p : Fin 4 → E3} (h : ¬ AffineIndependent ℝ p)
    (h1 : ∀ i j, dist (p i) (p j) ≤ 1) (hs : 5 < edgeSum p) :
    ∃ σ : Equiv.Perm (Fin 4), Cross (p (σ 0)) (p (σ 1)) (p (σ 2)) (p (σ 3)) := by
  obtain ⟨σ, ⟨a, b, c, ha, hb, hc, hsum, he⟩ | hσ⟩ := planar_split h
  · have := edgeSum_le_five (p := p ∘ σ) (fun i j => h1 _ _) ha hb hc hsum he
    rw [edgeSum_comp] at this
    linarith
  · exact ⟨σ, hσ⟩

theorem perm_pairs (f : Fin 4 → Fin 4 → ℝ) (hf : ∀ i j, f i j = f j i)
    (h1 : f 0 1 = 1) (h2 : f 2 3 = 1) (σ : Equiv.Perm (Fin 4))
    (hle : ∀ i j, f i j ≤ 1)
    (hc : f (σ 0) (σ 2) + f (σ 1) (σ 3) ≤ f (σ 0) (σ 1) + f (σ 2) (σ 3) ∧
      f (σ 0) (σ 3) + f (σ 1) (σ 2) ≤ f (σ 0) (σ 1) + f (σ 2) (σ 3)) :
    f (σ 0) (σ 1) = 1 ∧ f (σ 2) (σ 3) = 1 := by
  have key : ∀ σ : Equiv.Perm (Fin 4),
      (({σ 0, σ 1} : Finset (Fin 4)) = {0, 1} ∧ ({σ 2, σ 3} : Finset (Fin 4)) = {2, 3}) ∨
      (({σ 0, σ 1} : Finset (Fin 4)) = {2, 3} ∧ ({σ 2, σ 3} : Finset (Fin 4)) = {0, 1}) ∨
      (({σ 0, σ 2} : Finset (Fin 4)) = {0, 1} ∧ ({σ 1, σ 3} : Finset (Fin 4)) = {2, 3}) ∨
      (({σ 0, σ 2} : Finset (Fin 4)) = {2, 3} ∧ ({σ 1, σ 3} : Finset (Fin 4)) = {0, 1}) ∨
      (({σ 0, σ 3} : Finset (Fin 4)) = {0, 1} ∧ ({σ 1, σ 2} : Finset (Fin 4)) = {2, 3}) ∨
      (({σ 0, σ 3} : Finset (Fin 4)) = {2, 3} ∧ ({σ 1, σ 2} : Finset (Fin 4)) = {0, 1}) := by
    decide +kernel
  have pk : ∀ a b c d : Fin 4, ({a, b} : Finset (Fin 4)) = {c, d} →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    decide +kernel
  have pr : ∀ a b c d : Fin 4, ({a, b} : Finset (Fin 4)) = {c, d} → f c d = 1 → f a b = 1 := by
    intro a b c d h hcd
    rcases pk a b c d h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcd
    · rw [hf]; exact hcd
  have l1 := hle (σ 0) (σ 1)
  have l2 := hle (σ 2) (σ 3)
  rcases key σ with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨pr _ _ _ _ a h1, pr _ _ _ _ b h2⟩
  · exact ⟨pr _ _ _ _ a h2, pr _ _ _ _ b h1⟩
  · have := pr _ _ _ _ a h1; have := pr _ _ _ _ b h2; constructor <;> linarith [hc.1]
  · have := pr _ _ _ _ a h2; have := pr _ _ _ _ b h1; constructor <;> linarith [hc.1]
  · have := pr _ _ _ _ a h1; have := pr _ _ _ _ b h2; constructor <;> linarith [hc.2]
  · have := pr _ _ _ _ a h2; have := pr _ _ _ _ b h1; constructor <;> linarith [hc.2]

theorem cm6_len (p : Fin 4 → E3) : cm6 (len p) = 4 * vdet p ^ 2 := cm_eq_vdet p

/-- Lengths with a large sum that are not realizable can be raised to the
distances of four coplanar points with crossing unit segments. -/
theorem exists_unit_cross {x : Fin 6 → ℝ} (hx0 : ∀ i, 0 < x i) (hx1 : ∀ i, x i ≤ 1)
    (hs : 5 < ∑ i, x i) (hc : cm6 x ≤ 0) :
    ∃ p : Fin 4 → E3, (∀ i, x i ≤ len p i ∧ len p i ≤ 1) ∧
      ∃ σ : Equiv.Perm (Fin 4), Cross (p (σ 0)) (p (σ 1)) (p (σ 2)) (p (σ 3)) ∧
        dist (p (σ 0)) (p (σ 1)) = 1 ∧ dist (p (σ 2)) (p (σ 3)) = 1 := by
  obtain ⟨y, hy, hyc⟩ := exists_path hx1 hc
  have hy0 : ∀ i, 0 < y i := fun i => (hx0 i).trans_le (hy i).1
  have hys : 5 < ∑ i, y i := hs.trans_le (Finset.sum_le_sum fun i _ => (hy i).1)
  obtain ⟨p, hp, hpd⟩ := exists_planar hy0 (fun i => (hy i).2) hys hyc
  have hp1 : ∀ i j, dist (p i) (p j) ≤ 1 :=
    all_of_len (P := fun a _ => a ≤ 1) (q := p) zero_le_one (fun i => by rw [hp]; exact (hy i).2)
  obtain ⟨σ, hσ⟩ := exists_cross hpd hp1 (by rw [edgeSum_eq_len, hp]; exact hys)
  -- raise the crossing segments of `q = p ∘ σ`
  set q : Fin 4 → E3 := p ∘ σ with hq
  have hq1 : ∀ i j, dist (q i) (q j) ≤ 1 := fun i j => hp1 _ _
  let u : Fin 6 → ℝ := ![1, 1, len q 2, len q 3, len q 4, len q 5]
  have hqu : ∀ i, len q i ≤ u i := by
    intro i
    fin_cases i
    · exact hq1 0 1
    · exact hq1 2 3
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
  have hu1 : ∀ i, u i ≤ 1 := by
    intro i
    fin_cases i
    · exact le_rfl
    · exact le_rfl
    · exact hq1 0 2
    · exact hq1 1 3
    · exact hq1 0 3
    · exact hq1 1 2
  have hq0 : ∀ i, 0 < len q i := by
    have hpos : ∀ i j, i ≠ j → 0 < dist (p i) (p j) := by
      intro i j hij
      have h0 : ∀ k, len p k ≠ 0 := fun k => by rw [hp]; exact (hy0 k).ne'
      apply lt_of_le_of_ne dist_nonneg
      intro h
      have a0 : dist (p 0) (p 1) ≠ 0 := h0 0
      have a1 : dist (p 2) (p 3) ≠ 0 := h0 1
      have a2 : dist (p 0) (p 2) ≠ 0 := h0 2
      have a3 : dist (p 1) (p 3) ≠ 0 := h0 3
      have a4 : dist (p 0) (p 3) ≠ 0 := h0 4
      have a5 : dist (p 1) (p 2) ≠ 0 := h0 5
      have h' := h.symm
      have h'' : dist (p j) (p i) = 0 := by rw [dist_comm]; exact h'
      fin_cases i <;> fin_cases j <;> first | exact hij rfl | exact absurd h' (by assumption) | exact absurd h'' (by assumption)
    intro i
    fin_cases i
    · exact hpos _ _ (σ.injective.ne (by decide))
    · exact hpos _ _ (σ.injective.ne (by decide))
    · exact hpos _ _ (σ.injective.ne (by decide))
    · exact hpos _ _ (σ.injective.ne (by decide))
    · exact hpos _ _ (σ.injective.ne (by decide))
    · exact hpos _ _ (σ.injective.ne (by decide))
  have huc : cm6 u ≤ 0 := cm_raise hσ (hq1 0 1) (hq1 2 3)
  have hqs : 5 < ∑ i, len q i := by
    rw [← edgeSum_eq_len, hq, edgeSum_comp, edgeSum_eq_len, hp]; exact hys
  obtain ⟨z, hz, hzc⟩ := exists_path hu1 huc
  have hz0 : ∀ i, 0 < z i := fun i => (hq0 i).trans_le ((hqu i).trans (hz i).1)
  have hzs : 5 < ∑ i, z i :=
    hqs.trans_le (Finset.sum_le_sum fun i _ => (hqu i).trans (hz i).1)
  obtain ⟨r, hr, hrd⟩ := exists_planar hz0 (fun i => (hz i).2) hzs hzc
  have hr1 : ∀ i j, dist (r i) (r j) ≤ 1 :=
    all_of_len (P := fun a _ => a ≤ 1) (q := r) zero_le_one (fun i => by rw [hr]; exact (hz i).2)
  have hqr : ∀ i j, dist (q i) (q j) ≤ dist (r i) (r j) :=
    all_of_len (P := fun a b => a ≤ b) le_rfl
      (fun i => by rw [hr]; exact (hqu i).trans (hz i).1)
  obtain ⟨τ, hτ⟩ := exists_cross hrd hr1 (by rw [edgeSum_eq_len, hr]; exact hzs)
  have r01 : dist (r 0) (r 1) = 1 := by
    have : len r 0 = z 0 := by rw [hr]
    exact this.trans (le_antisymm (hz 0).2 (hz 0).1)
  have r23 : dist (r 2) (r 3) = 1 := by
    have : len r 1 = z 1 := by rw [hr]
    exact this.trans (le_antisymm (hz 1).2 (hz 1).1)
  have hd := cross_diag hτ
  have hun := perm_pairs (fun i j => dist (r i) (r j)) (fun i j => dist_comm _ _) r01 r23 τ hr1
    hd
  refine ⟨r ∘ σ.symm, ?_, τ.trans σ, ?_⟩
  · have a1 : ∀ i j, dist (p i) (p j) ≤ dist ((r ∘ σ.symm) i) ((r ∘ σ.symm) j) := by
      intro i j
      have := hqr (σ.symm i) (σ.symm j)
      simpa [hq] using this
    intro i
    refine ⟨((hy i).1.trans (by rw [hp])).trans (len_le_of_all a1 i), ?_⟩
    fin_cases i
    · exact hr1 _ _
    · exact hr1 _ _
    · exact hr1 _ _
    · exact hr1 _ _
    · exact hr1 _ _
    · exact hr1 _ _
  · simpa using ⟨hτ, hun⟩

/-- Crossing unit segments with all distances at most one. -/
theorem edgeSum_le_of_cross {p : Fin 4 → E3} (h1 : ∀ i j, dist (p i) (p j) ≤ 1)
    (hc : Cross (p 0) (p 1) (p 2) (p 3)) (h01 : dist (p 0) (p 1) = 1)
    (h23 : dist (p 2) (p 3) = 1) : edgeSum p ≤ 4 + alpha := by
  obtain ⟨l, m, a, b, c, d, e⟩ := hc
  obtain ⟨q1, q2, q3, q4⟩ := cross_sides e
  have hU : ‖p 1 - p 0‖ = 1 := by rw [← dist_eq_norm, dist_comm, h01]
  have hV : ‖p 3 - p 2‖ = 1 := by rw [← dist_eq_norm, dist_comm, h23]
  have := sideSum_le hU hV a b c d
    (sideMax_le_iff.2 ⟨by rw [← q1]; exact h1 _ _, by rw [← q2]; exact h1 _ _,
      by rw [← q3]; exact h1 _ _, by rw [← q4]; exact h1 _ _⟩)
  unfold sideSum at this
  rw [← q1, ← q2, ← q3, ← q4] at this
  unfold edgeSum; linarith

/-- The Cayley-Menger value is positive above the threshold. -/
theorem cm6_pos {x : Fin 6 → ℝ} (hx0 : ∀ i, 0 < x i) (hx1 : ∀ i, x i ≤ 1)
    (hs : 4 + alpha < ∑ i, x i) : 0 < cm6 x := by
  by_contra hc
  push Not at hc
  have ha := alpha_bounds.1
  norm_num at ha
  obtain ⟨p, hp, σ, h1, h2, h3⟩ := exists_unit_cross hx0 hx1 (by linarith) hc
  have hp1 : ∀ i j, dist (p i) (p j) ≤ 1 :=
    all_of_len (P := fun a _ => a ≤ 1) (q := p) zero_le_one (fun i => (hp i).2)
  have := edgeSum_le_of_cross (p := p ∘ σ) (fun i j => hp1 _ _) h1 h2 h3
  rw [edgeSum_comp, edgeSum_eq_len] at this
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hp i).1
  linarith

theorem cm6_scale (x : Fin 6 → ℝ) (c : ℝ) : cm6 (fun i => c * x i) = c ^ 6 * cm6 x := by
  unfold cm6 cm; ring

/-- The threshold for lengths at most `D`. -/
theorem cm6_pos_scaled {x : Fin 6 → ℝ} {D : ℝ} (hx0 : ∀ i, 0 < x i) (hx1 : ∀ i, x i ≤ D)
    (hs : (4 + alpha) * D < ∑ i, x i) : 0 < cm6 x := by
  have hD : 0 < D := (hx0 0).trans_le (hx1 0)
  have h := cm6_pos (x := fun i => D⁻¹ * x i) (fun i => mul_pos (inv_pos.2 hD) (hx0 i))
    (fun i => by rw [inv_mul_le_iff₀ hD, mul_one]; exact hx1 i)
    (by rw [← Finset.mul_sum, lt_inv_mul_iff₀ hD]; linarith)
  rw [cm6_scale] at h
  exact (mul_pos_iff_of_pos_left (by positivity)).1 h

/-- Real lengths above the threshold are realizable. -/
theorem realizable_of_sum {D x01 x23 x02 x13 x03 x12 : ℝ} (h01 : 0 < x01)
    (h23 : 0 < x23) (h02 : 0 < x02) (h13 : 0 < x13) (h03 : 0 < x03) (h12 : 0 < x12)
    (h01' : x01 ≤ D) (h23' : x23 ≤ D) (h02' : x02 ≤ D) (h13' : x13 ≤ D) (h03' : x03 ≤ D)
    (h12' : x12 ≤ D) (hs : (4 + alpha) * D < x01 + x23 + x02 + x13 + x03 + x12) :
    Realizable x01 x23 x02 x13 x03 x12 := by
  have ha := alpha_bounds.1
  norm_num at ha
  have hD : 0 < D := by linarith
  have hs5 : 5 * D < x01 + x23 + x02 + x13 + x03 + x12 := by nlinarith
  rw [realizable_iff h01 h23 h02 h13 h03 h12]
  refine ⟨⟨by linarith, by linarith, by linarith⟩, ?_⟩
  refine cm6_pos_scaled (x := ![x01, x23, x02, x13, x03, x12]) (D := D) ?_ ?_ ?_
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
  · rw [sum_six]; simpa using hs

/-- Four coplanar points with distances at most `D`. -/
theorem coplanar_edgeSum_le {p : Fin 4 → E3} (h : ¬ AffineIndependent ℝ p) {D : ℝ}
    (hD : ∀ i j, dist (p i) (p j) ≤ D) : edgeSum p ≤ (4 + alpha) * D := by
  by_contra hn
  push Not at hn
  have ha := alpha_bounds.1
  norm_num at ha
  have hD0 : 0 ≤ D := dist_nonneg.trans (hD 0 1)
  have hD5 : 5 * D ≤ (4 + alpha) * D := by nlinarith
  have hl1 : ∀ i, len p i ≤ D := by
    intro i
    fin_cases i
    · exact hD 0 1
    · exact hD 2 3
    · exact hD 0 2
    · exact hD 1 3
    · exact hD 0 3
    · exact hD 1 2
  rw [edgeSum_eq_len] at hn
  have hs := hn
  rw [sum_six] at hs
  have hl0 : ∀ i, 0 < len p i := by
    have a0 := hl1 0
    have a1 := hl1 1
    have a2 := hl1 2
    have a3 := hl1 3
    have a4 := hl1 4
    have a5 := hl1 5
    intro i
    fin_cases i
    · change 0 < len p 0; linarith
    · change 0 < len p 1; linarith
    · change 0 < len p 2; linarith
    · change 0 < len p 3; linarith
    · change 0 < len p 4; linarith
    · change 0 < len p 5; linarith
  have hpos := cm6_pos_scaled hl0 hl1 hn
  rw [cm6_len] at hpos
  rw [affineIndependent_iff_vdet] at h
  push Not at h
  rw [h] at hpos
  norm_num at hpos

/-- The kite attains the bound. -/
theorem exists_coplanar_edgeSum_eq : ∃ p : Fin 4 → E3, ¬ AffineIndependent ℝ p ∧
    (∀ i j, dist (p i) (p j) ≤ 1) ∧ edgeSum p = 4 + alpha := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha := alpha_sq
  have hap := alpha_pos
  have hab := alpha_bounds.2
  norm_num at hab
  let p : Fin 4 → E3 :=
    ![!₂[0, 0, 0], !₂[1, 0, 0], !₂[√3 / 2, 1 / 2, 0], !₂[√3 / 2, -1 / 2, 0]]
  have key : ∀ (a b : E3) (r : ℝ), 0 ≤ r → (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2
      + (a 2 - b 2) ^ 2 = r ^ 2 → dist a b = r := by
    intro a b r hr h
    rw [← sq_eq_sq₀ dist_nonneg hr, dist_sq_eq, h]
  have hl : len p = ![1, 1, 1, alpha / 2, 1, alpha / 2] := by
    ext i
    fin_cases i
    · exact key _ _ 1 (by norm_num) (by simp [p])
    · exact key _ _ 1 (by norm_num) (by simp [p]; norm_num)
    · exact key _ _ 1 (by norm_num) (by simp [p]; linarith)
    · exact key _ _ (alpha / 2) (by linarith) (by simp [p]; linarith)
    · exact key _ _ 1 (by norm_num) (by simp [p]; linarith)
    · exact key _ _ (alpha / 2) (by linarith) (by simp [p]; linarith)
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [affineIndependent_iff_vdet]
    simp [vdet, p]
  · refine all_of_len (P := fun a _ => a ≤ 1) (q := p) zero_le_one (fun i => ?_)
    rw [hl]
    fin_cases i <;> simp <;> linarith
  · rw [edgeSum_eq_len, hl, sum_six]; simp; ring

end EastHendriksenParkTetrahedra
