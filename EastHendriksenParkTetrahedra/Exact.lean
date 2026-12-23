/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EastHendriksenParkTetrahedra.Legs
public import EastHendriksenParkTetrahedra.Gap

/-!
# The exact stable range

For `d ≥ 2` and `k ≤ 6 d` the count with edge sum `6 d - k` equals the number of
deficit orbits exactly when `4 d + legMax d < 6 d - k`.
-/

@[expose] public section

namespace EastHendriksenParkTetrahedra

/-- Relabel a labelling by a permutation. -/
def pull (e : Mat) (σ : Equiv.Perm (Fin 4)) : Mat := fun i j => e (σ i) (σ j)

theorem pull_sum {e : Mat} (hs : ∀ i j, e i j = e j i) (hd : ∀ i, e i i = 0)
    (σ : Equiv.Perm (Fin 4)) :
    pull e σ 0 1 + pull e σ 0 2 + pull e σ 0 3 + pull e σ 1 2 + pull e σ 1 3 + pull e σ 2 3
      = e 0 1 + e 0 2 + e 0 3 + e 1 2 + e 1 3 + e 2 3 := by
  have dbl : ∀ f : Mat, (∀ i j, f i j = f j i) → (∀ i, f i i = 0) →
      ∑ i, ∑ j, f i j = 2 * (f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3) := by
    intro f hs hd
    simp only [Fin.sum_univ_four, hd]
    rw [hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]
    ring
  have h : ∑ i, ∑ j, pull e σ i j = ∑ i, ∑ j, e i j := by
    rw [← Equiv.sum_comp σ fun i => ∑ j, e i j]
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ fun j => e (σ i) j
  have h1 := dbl e hs hd
  have h2 := dbl (pull e σ) (fun i j => hs _ _) (fun i => hd _)
  omega

theorem IsDeficit.pull {k : ℕ} {e : Mat} (h : IsDeficit k e) (σ : Equiv.Perm (Fin 4)) :
    IsDeficit k (pull e σ) := by
  refine ⟨fun i j => h.symm _ _, fun i => h.diag _, by rw [pull_sum h.symm h.diag, h.sum_eq], ?_⟩
  obtain ⟨i, j, hij, h0⟩ := h.exists_zero
  exact ⟨σ.symm i, σ.symm j, σ.symm.injective.ne hij,
    by simpa [EastHendriksenParkTetrahedra.pull] using h0⟩

theorem compl_sum {d k : ℕ} {e : Mat} (he : IsDeficit k e) (hlt : ∀ i j, e i j < d) :
    compl d e 0 1 + compl d e 2 3 + compl d e 0 2 + compl d e 1 3 + compl d e 0 3
      + compl d e 1 2 + k = 6 * d := by
  rw [compl_ne (by decide), compl_ne (by decide), compl_ne (by decide), compl_ne (by decide),
    compl_ne (by decide), compl_ne (by decide)]
  have := he.sum_eq
  have := hlt 0 1
  have := hlt 0 2
  have := hlt 0 3
  have := hlt 1 2
  have := hlt 1 3
  have := hlt 2 3
  omega

theorem compl_le {d : ℕ} {e : Mat} (i j : Fin 4) : compl d e i j ≤ d := by
  unfold compl; split_ifs <;> omega

/-- For `k < d`, not being realizable means a nonpositive Cayley-Menger value. -/
theorem cm_le_of_notMem {d k : ℕ} (hkd : k < d) {e : Mat} (he : IsDeficit k e)
    (hn : e ∉ realDef d k) :
    cm ((compl d e 0 1 : ℝ) ^ 2) ((compl d e 2 3 : ℝ) ^ 2) ((compl d e 0 2 : ℝ) ^ 2)
      ((compl d e 1 3 : ℝ) ^ 2) ((compl d e 0 3 : ℝ) ^ 2) ((compl d e 1 2 : ℝ) ^ 2) ≤ 0 := by
  have hlt : ∀ i j, e i j < d := fun i j => (he.le i j).trans_lt hkd
  have hpos : ∀ i j, i ≠ j → 0 < compl d e i j := fun i j hij => by
    rw [compl_ne hij]; have := hlt i j; omega
  have hpos' : ∀ i j, i ≠ j → (0 : ℝ) < compl d e i j := fun i j hij => by
    exact_mod_cast hpos i j hij
  by_contra hc
  push Not at hc
  apply hn
  refine ⟨he, hlt, (realizable_nat hpos).1 ?_⟩
  rw [realizable_iff (hpos' _ _ (by decide)) (hpos' _ _ (by decide)) (hpos' _ _ (by decide))
    (hpos' _ _ (by decide)) (hpos' _ _ (by decide)) (hpos' _ _ (by decide))]
  refine ⟨?_, hc⟩
  have h1 := compl_sum he hlt
  have a1 := compl_le (d := d) (e := e) 0 1
  have a2 := compl_le (d := d) (e := e) 0 2
  have a3 := compl_le (d := d) (e := e) 0 3
  have a4 := compl_le (d := d) (e := e) 1 2
  have a5 := compl_le (d := d) (e := e) 1 3
  have a6 := compl_le (d := d) (e := e) 2 3
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (by omega : compl d e 0 1 < compl d e 0 2 + compl d e 1 2)
  · exact_mod_cast (by omega : compl d e 0 2 < compl d e 0 1 + compl d e 1 2)
  · exact_mod_cast (by omega : compl d e 1 2 < compl d e 0 1 + compl d e 0 2)

/-- The Cayley-Menger value of a paw. -/
theorem paw_iff {d u v : ℝ} (hd : 0 < d) (hu : 0 < u) (hu' : u ≤ d) (hv : 0 < v)
    (hv' : v ≤ d) :
    d ^ 2 * (-d ^ 4 + 2 * d ^ 2 * (u ^ 2 + v ^ 2) - u ^ 4 - v ^ 4 + u ^ 2 * v ^ 2) ≤ 0
      ↔ u ^ 2 + v ^ 2 + √3 * (u * v) ≤ d ^ 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h31 := sqrt3_bounds.1
  norm_num at h31
  have e : d ^ 2 * (-d ^ 4 + 2 * d ^ 2 * (u ^ 2 + v ^ 2) - u ^ 4 - v ^ 4 + u ^ 2 * v ^ 2)
      = d ^ 2 * (d ^ 2 - (u ^ 2 + v ^ 2 - √3 * (u * v)))
        * ((u ^ 2 + v ^ 2 + √3 * (u * v)) - d ^ 2) := by
    linear_combination (-(d ^ 2 * u ^ 2 * v ^ 2)) * h3
  have huv : 0 < u * v := mul_pos hu hv
  have hf : 0 < d ^ 2 - (u ^ 2 + v ^ 2 - √3 * (u * v)) := by
    have : u * v < √3 * (u * v) := by nlinarith
    rcases le_total u v with h | h
    · have : u ^ 2 ≤ u * v := by nlinarith
      have : v ^ 2 ≤ d ^ 2 := by gcongr
      linarith
    · have : v ^ 2 ≤ u * v := by nlinarith
      have : u ^ 2 ≤ d ^ 2 := by gcongr
      linarith
  rw [e]
  have hp : 0 < d ^ 2 * (d ^ 2 - (u ^ 2 + v ^ 2 - √3 * (u * v))) := by positivity
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have := mul_pos hp (sub_pos.2 hn)
    linarith
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)

/-- Just above the threshold, a labelling that is not realizable yields a leg pair `x, y` with
`x + y + k = 2 d`. -/
theorem exists_paw {d k : ℕ} (hd : 29 ≤ d) {φ : ℝ} (hφ : 0 ≤ φ) (hφ' : φ ≤ 1 / 500)
    (hk : (k : ℝ) = (2 - alpha) * d + φ) {e : Mat} (he : IsDeficit k e)
    (hn : e ∉ realDef d k) : ∃ x y, LegPair d x y ∧ x + y + k = 2 * d := by
  have ha := alpha_bounds
  norm_num at ha
  have hd29 : (29 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hkd : k < d := by
    have : (k : ℝ) < d := by nlinarith
    exact_mod_cast this
  have hlt : ∀ i j, e i j < d := fun i j => (he.le i j).trans_lt hkd
  have hpos' : ∀ i j, i ≠ j → (0 : ℝ) < compl d e i j := fun i j hij => by
    have : 0 < compl d e i j := by rw [compl_ne hij]; have := hlt i j; omega
    exact_mod_cast this
  have hle' : ∀ i j, (compl d e i j : ℝ) ≤ d := fun i j => by exact_mod_cast compl_le i j
  have hsum : (compl d e 0 1 + compl d e 2 3 + compl d e 0 2 + compl d e 1 3 + compl d e 0 3
      + compl d e 1 2 + k : ℝ) = 6 * d := by exact_mod_cast compl_sum he hlt
  set y : Fin 6 → ℝ := ![(compl d e 0 1 : ℝ), compl d e 2 3, compl d e 0 2, compl d e 1 3,
    compl d e 0 3, compl d e 1 2] with hy
  have hdi : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 hd0
  have hdd : (d : ℝ)⁻¹ * d = 1 := inv_mul_cancel₀ hd0.ne'
  have hy0 : ∀ i, 0 < y i := by
    intro i; fin_cases i <;> exact hpos' _ _ (by decide)
  have hy1 : ∀ i, y i ≤ d := by
    intro i; fin_cases i <;> exact hle' _ _
  have hys : ∑ i, y i = 6 * d - k := by
    rw [sum_six]; simp only [hy]; simp; linarith
  have hxs : ∑ i, (d : ℝ)⁻¹ * y i = 4 + alpha - (d : ℝ)⁻¹ * φ := by
    rw [← Finset.mul_sum, hys, hk]; linear_combination (4 + alpha) * hdd
  have hδ1 : (d : ℝ)⁻¹ * φ ≤ (d : ℝ)⁻¹ / 500 := by nlinarith
  have hδ0 : 0 ≤ (d : ℝ)⁻¹ * φ := by positivity
  have hh : (d : ℝ)⁻¹ ≤ 1 / 29 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hd29
  obtain ⟨p, hp, σ, hcr, h01, h23⟩ := exists_unit_cross (x := fun i => (d : ℝ)⁻¹ * y i)
    (fun i => mul_pos hdi (hy0 i)) (fun i => by
      rw [inv_mul_le_iff₀ hd0, mul_one]; exact hy1 i)
    (by rw [hxs]; linarith)
    (by
      rw [cm6_scale]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (cm_le_of_notMem hkd he hn))
  have hp1 : ∀ i j, dist (p i) (p j) ≤ 1 :=
    all_of_len (P := fun a _ => a ≤ 1) (q := p) zero_le_one (fun i => (hp i).2)
  have hS := edgeSum_le_of_cross (p := p ∘ σ) (fun i j => hp1 _ _) hcr h01 h23
  rw [edgeSum_comp] at hS
  have hlo : ∀ i, (d : ℝ)⁻¹ * y i ≤ len p i := fun i => (hp i).1
  have hS' : ∑ i, len p i ≤ 4 + alpha := by rw [← edgeSum_eq_len]; exact hS
  have hup : ∀ i, len p i ≤ (d : ℝ)⁻¹ * y i + (d : ℝ)⁻¹ * φ := by
    rw [sum_six] at hS' hxs
    have b0 := hlo 0
    have b1 := hlo 1
    have b2 := hlo 2
    have b3 := hlo 3
    have b4 := hlo 4
    have b5 := hlo 5
    intro i
    fin_cases i
    · change len p 0 ≤ (d : ℝ)⁻¹ * y 0 + _; linarith
    · change len p 1 ≤ (d : ℝ)⁻¹ * y 1 + _; linarith
    · change len p 2 ≤ (d : ℝ)⁻¹ * y 2 + _; linarith
    · change len p 3 ≤ (d : ℝ)⁻¹ * y 3 + _; linarith
    · change len p 4 ≤ (d : ℝ)⁻¹ * y 4 + _; linarith
    · change len p 5 ≤ (d : ℝ)⁻¹ * y 5 + _; linarith
  -- comparison of all distances with the labelling
  have hcs : ∀ i j, compl d e i j = compl d e j i := fun i j => by
    simp only [compl, he.symm i j, eq_comm]
  have hall : ∀ i j, (d : ℝ)⁻¹ * compl d e i j ≤ dist (p i) (p j) ∧
      dist (p i) (p j) ≤ (d : ℝ)⁻¹ * compl d e i j + (d : ℝ)⁻¹ * φ := by
    have hdg : ∀ i, (d : ℝ)⁻¹ * compl d e i i ≤ dist (p i) (p i) ∧
        dist (p i) (p i) ≤ (d : ℝ)⁻¹ * compl d e i i + (d : ℝ)⁻¹ * φ := by
      intro i; rw [dist_self]; simpa [compl] using hδ0
    have hsw : ∀ i j, ((d : ℝ)⁻¹ * compl d e i j ≤ dist (p i) (p j) ∧
        dist (p i) (p j) ≤ (d : ℝ)⁻¹ * compl d e i j + (d : ℝ)⁻¹ * φ) →
        ((d : ℝ)⁻¹ * compl d e j i ≤ dist (p j) (p i) ∧
        dist (p j) (p i) ≤ (d : ℝ)⁻¹ * compl d e j i + (d : ℝ)⁻¹ * φ) := by
      intro i j h; rwa [dist_comm, hcs j i]
    intro i j
    fin_cases i <;> fin_cases j
    · exact hdg 0
    · exact ⟨hlo 0, hup 0⟩
    · exact ⟨hlo 2, hup 2⟩
    · exact ⟨hlo 4, hup 4⟩
    · exact hsw 0 1 ⟨hlo 0, hup 0⟩
    · exact hdg 1
    · exact ⟨hlo 5, hup 5⟩
    · exact ⟨hlo 3, hup 3⟩
    · exact hsw 0 2 ⟨hlo 2, hup 2⟩
    · exact hsw 1 2 ⟨hlo 5, hup 5⟩
    · exact hdg 2
    · exact ⟨hlo 1, hup 1⟩
    · exact hsw 0 3 ⟨hlo 4, hup 4⟩
    · exact hsw 1 3 ⟨hlo 3, hup 3⟩
    · exact hsw 2 3 ⟨hlo 1, hup 1⟩
    · exact hdg 3
  have hlong : ∀ i j, dist (p i) (p j) = 1 → compl d e i j = d := by
    intro i j h1
    by_contra hne
    have h2 := compl_le (d := d) (e := e) i j
    have h3 : compl d e i j + 1 ≤ d := by omega
    have h4 : (compl d e i j + 1 : ℝ) ≤ d := by exact_mod_cast h3
    have h5 := (hall i j).2
    nlinarith
  have hdich : ∀ i j, dist (p i) (p j) = 1 ∨
      dist (p i) (p j) ≤ 1 - (d : ℝ)⁻¹ + (d : ℝ)⁻¹ * φ := by
    intro i j
    have h2 := compl_le (d := d) (e := e) i j
    rcases h2.eq_or_lt with h | h
    · left
      apply le_antisymm (hp1 i j)
      have := (hall i j).1
      rw [h, hdd] at this
      exact this
    · right
      have h4 : (compl d e i j + 1 : ℝ) ≤ d := by exact_mod_cast h
      have h5 := (hall i j).2
      nlinarith
  obtain ⟨l, m, l0, l1, m0, m1, hO⟩ := hcr
  obtain ⟨q1, q2, q3, q4⟩ := cross_sides hO
  have hU : ‖p (σ 1) - p (σ 0)‖ = 1 := by rw [← dist_eq_norm, dist_comm, h01]
  have hV : ‖p (σ 3) - p (σ 2)‖ = 1 := by rw [← dist_eq_norm, dist_comm, h23]
  have hbig : 2 + alpha - (d : ℝ)⁻¹ * φ ≤
      sideSum (p (σ 1) - p (σ 0)) (p (σ 3) - p (σ 2)) l m := by
    have h1 : 4 + alpha - (d : ℝ)⁻¹ * φ ≤ edgeSum (p ∘ σ) := by
      rw [edgeSum_comp, edgeSum_eq_len, ← hxs]
      exact Finset.sum_le_sum fun i _ => hlo i
    unfold edgeSum at h1
    simp only [Function.comp_apply] at h1
    rw [h01, h23, dist_comm (p (σ 1)) (p (σ 2)), dist_comm (p (σ 2)) (p (σ 1))] at h1
    unfold sideSum
    linarith
  have htwo := two_sides hU hV l0 l1 m0 m1 hdi hh hδ0 hδ1 hbig
    (by rw [← q1]; exact hdich _ _) (by rw [← q2]; exact hdich _ _)
    (by rw [← q3]; exact hdich _ _) (by rw [← q4]; exact hdich _ _)
  rw [← q1, ← q2, ← q3, ← q4] at htwo
  -- the relabelled labelling is a paw
  have he' := he.pull σ
  have hn' : pull e σ ∉ realDef d k := fun h =>
    hn (realDef_rel (by omega) ⟨σ, fun _ _ => rfl⟩ h)
  have hcm := cm_le_of_notMem hkd he' hn'
  have hlt' : ∀ i j, pull e σ i j < d := fun i j => hlt _ _
  have hs' := compl_sum he' hlt'
  have hM : ∀ i j, compl d (pull e σ) i j = compl d e (σ i) (σ j) := fun i j => by
    simp only [compl, pull, σ.injective.eq_iff]
  have hMs : ∀ i j, compl d (pull e σ) i j = compl d (pull e σ) j i := fun i j => by
    rw [hM, hM, hcs]
  have hMp : ∀ i j, i ≠ j → 0 < compl d (pull e σ) i j := fun i j hij => by
    rw [compl_ne hij]; have := hlt' i j; omega
  have hMl : ∀ i j, compl d (pull e σ) i j ≤ d := fun i j => compl_le i j
  have m01 : compl d (pull e σ) 0 1 = d := by rw [hM]; exact hlong _ _ h01
  have m23 : compl d (pull e σ) 2 3 = d := by rw [hM]; exact hlong _ _ h23
  have fin : ∀ i j i' j', i ≠ j → i' ≠ j' →
      (cm ((compl d (pull e σ) 0 1 : ℝ) ^ 2) ((compl d (pull e σ) 2 3 : ℝ) ^ 2)
        ((compl d (pull e σ) 0 2 : ℝ) ^ 2) ((compl d (pull e σ) 1 3 : ℝ) ^ 2)
        ((compl d (pull e σ) 0 3 : ℝ) ^ 2) ((compl d (pull e σ) 1 2 : ℝ) ^ 2)
      = (d : ℝ) ^ 2 * (-(d : ℝ) ^ 4 + 2 * (d : ℝ) ^ 2 * ((compl d (pull e σ) i j : ℝ) ^ 2
        + (compl d (pull e σ) i' j' : ℝ) ^ 2) - (compl d (pull e σ) i j : ℝ) ^ 4
        - (compl d (pull e σ) i' j' : ℝ) ^ 4
        + (compl d (pull e σ) i j : ℝ) ^ 2 * (compl d (pull e σ) i' j' : ℝ) ^ 2)) →
      LegPair d (compl d (pull e σ) i j) (compl d (pull e σ) i' j') := by
    intro i j i' j' h h' hc
    rw [hc] at hcm
    refine ⟨hMp _ _ h, hMl _ _, hMp _ _ h', hMl _ _, (paw_iff hd0 ?_ ?_ ?_ ?_).1 hcm⟩
    · exact_mod_cast hMp _ _ h
    · exact_mod_cast hMl _ _
    · exact_mod_cast hMp _ _ h'
    · exact_mod_cast hMl _ _
  rcases htwo with ⟨t1, t2⟩ | ⟨t1, t2⟩ | ⟨t1, t2⟩ | ⟨t1, t2⟩
  · have a1 : compl d (pull e σ) 0 2 = d := by rw [hM]; exact hlong _ _ t1
    have a2 : compl d (pull e σ) 1 2 = d := by rw [hM]; exact hlong _ _ t2
    refine ⟨_, _, fin 1 3 0 3 (by decide) (by decide) ?_, by omega⟩
    rw [m01, m23, a1, a2]; unfold cm; ring
  · have a1 : compl d (pull e σ) 1 2 = d := by rw [hM]; exact hlong _ _ t1
    have a2 : compl d (pull e σ) 1 3 = d := by rw [hM]; exact hlong _ _ t2
    refine ⟨_, _, fin 0 2 0 3 (by decide) (by decide) ?_, by omega⟩
    rw [m01, m23, a1, a2]; unfold cm; ring
  · have a1 : compl d (pull e σ) 1 3 = d := by rw [hM]; exact hlong _ _ t1
    have a2 : compl d (pull e σ) 0 3 = d := by rw [hM]; exact hlong _ _ t2
    refine ⟨_, _, fin 0 2 1 2 (by decide) (by decide) ?_, by omega⟩
    rw [m01, m23, a1, a2]; unfold cm; ring
  · have a1 : compl d (pull e σ) 0 3 = d := by rw [hM]; exact hlong _ _ t1
    have a2 : compl d (pull e σ) 0 2 = d := by rw [hM]; exact hlong _ _ t2
    refine ⟨_, _, fin 1 3 1 2 (by decide) (by decide) ?_, by omega⟩
    rw [m01, m23, a1, a2]; unfold cm; ring

/-- One edge carries the whole deficit. -/
theorem exists_notMem_single {d k : ℕ} (h : d ≤ k) : ∃ e, IsDeficit k e ∧ e ∉ realDef d k := by
  refine ⟨![![0, k, 0, 0], ![k, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i; fin_cases i <;> rfl
  · simp
  · exact ⟨2, 3, by decide, rfl⟩
  · intro hm
    have := hm.2.1 0 1
    simp at this
    omega

/-- A feasible pair of legs gives a paw that is not realizable. -/
theorem exists_notMem_paw {d k x y : ℕ} (h : LegPair d x y) (hs : x + y + k = 2 * d) :
    ∃ e, IsDeficit k e ∧ e ∉ realDef d k := by
  obtain ⟨a, b, c, f, g⟩ := h
  refine ⟨![![0, 0, 0, d - y], ![0, 0, 0, d - x], ![0, 0, 0, 0], ![d - y, d - x, 0, 0]],
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i; fin_cases i <;> rfl
  · simp; omega
  · exact ⟨2, 3, by decide, rfl⟩
  · intro hm
    have hc := hm.2.2.2
    rw [← Int.cast_pos (R := ℝ), cm_cast] at hc
    have e1 : d - (d - y) = y := by omega
    have e2 : d - (d - x) = x := by omega
    simp [compl, e1, e2] at hc
    have hd : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hx : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hy : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
    have := (paw_iff hd hx (by exact_mod_cast b) hy (by exact_mod_cast f)).2 g
    unfold cm at hc
    nlinarith

theorem exists_legs {d s : ℕ} (hd : 2 ≤ d) (h2 : 2 ≤ s) (hs : s ≤ legMax d) :
    ∃ x y, LegPair d x y ∧ x + y = s := by
  classical
  have hne : ∃ x y, LegPair d x y ∧ x + y = legMax d := by
    have h11 : LegPair d 1 1 := legPair_even le_rfl ((two_le_floor hd).trans' (by omega))
    rw [legPair_iff] at h11
    have hex : (((Finset.Icc 1 d ×ˢ Finset.Icc 1 d).filter fun z : ℕ × ℕ =>
        Real.arcsin ((z.1 : ℝ) / (2 * d)) + Real.arcsin ((z.2 : ℝ) / (2 * d))
          ≤ Real.pi / 6)).Nonempty :=
      ⟨(1, 1), by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨h11.1, h11.2.1⟩, h11.2.2⟩⟩
    obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_sup _ hex fun z : ℕ × ℕ => z.1 + z.2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hz
    refine ⟨z.1, z.2, legPair_iff.2 ⟨hz.1.1, hz.1.2, hz.2⟩, ?_⟩
    rw [← he]
    unfold legMax
    congr!
  obtain ⟨x, y, h, hxy⟩ := hne
  have hx := h.1
  have hy := h.2.2.1
  rcases le_total x (s - 1) with hc | hc
  · exact ⟨x, s - x, h.mono hx (by omega) le_rfl (by omega), by omega⟩
  · exact ⟨s - 1, 1, h.mono (by omega) le_rfl hc hy, by omega⟩

/-- The exact stable range. -/
theorem stable_iff {d k : ℕ} (hd : 2 ≤ d) (hk : k ≤ 6 * d) :
    tetraCount d (6 * d - k) = deficitOrbits k ↔ 4 * d + legMax d < 6 * d - k := by
  rw [tetraCount_eq_iff hk]
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have hno : ∃ e, IsDeficit k e ∧ e ∉ realDef d k := by
      rcases le_or_gt d k with hdk | hdk
      · exact exists_notMem_single hdk
      · obtain ⟨x, y, hp, hs⟩ := exists_legs (s := 2 * d - k) hd (by omega) (by omega)
        exact exists_notMem_paw hp (by omega)
    obtain ⟨e, he, hn⟩ := hno
    exact hn (h e he)
  · intro h e he
    have key : ∀ s : ℕ, ⌊alpha * d⌋₊ < s → s + k = 2 * d → e ∈ realDef d k := by
      intro s hs hsk
      have h1 := (Nat.floor_lt (mul_nonneg alpha_pos.le d.cast_nonneg)).1 hs
      have h2 : (s + k : ℝ) = 2 * d := by exact_mod_cast hsk
      exact mem_realDef_of_lt (by linarith) he
    by_cases hE : d ∈ exceptional
    · have hL := legMax_of_mem hE
      rcases Nat.lt_or_ge ⌊alpha * d⌋₊ (2 * d - k) with hlt | hge
      · exact key _ hlt (by omega)
      · by_contra hn
        have hE' := exceptional_iff.1 hE
        obtain ⟨m, hm, hm'⟩ := hE'
        obtain ⟨f1, f2, f3⟩ := exceptional_facts hm hm'
        have hq : 2 * m + 1 + k = 2 * d := by omega
        have hq' : (2 * m + 1 + k : ℝ) = 2 * d := by exact_mod_cast hq
        obtain ⟨x, y, hp, hs⟩ := exists_paw (φ := alpha * d - (2 * m + 1)) f1 f2 f3
          (by linarith) he hn
        exact no_legPair_of_mem hE hp (by omega)
    · exact key (2 * d - k) (by rw [← legMax_of_notMem hd hE]; omega) (by omega)

end EastHendriksenParkTetrahedra
