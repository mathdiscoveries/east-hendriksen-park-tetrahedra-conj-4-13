/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EastHendriksenParkTetrahedra.Exact
public import Mathlib.Tactic.IntervalCases

/-!
# Thin tetrahedra

The count with longest edge `d` and edge sum `3 d + 5`, for `d ≥ 1110`.
-/

@[expose] public section

namespace EastHendriksenParkTetrahedra

/-- A labelling with given six labels. -/
def mkT (a b c x y z : ℕ) : Mat :=
  ![![0, a, b, c], ![a, 0, x, y], ![b, x, 0, z], ![c, y, z, 0]]

theorem eq_mkT {e : Mat} (hs : ∀ i j, e i j = e j i) (hd : ∀ i, e i i = 0) :
    e = mkT (e 0 1) (e 0 2) (e 0 3) (e 1 2) (e 1 3) (e 2 3) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    first
      | exact hd _
      | rfl
      | exact hs _ _

/-- `Fam d f t b c x y z` says that the six lengths `d, b, c, x, y, z` belong to family `f` with
parameter `t`. -/
def Fam (d f t b c x y z : ℕ) : Prop :=
  (f = 0 ∧ z = 3 ∧ b + t = d ∧ c + t + 2 = d ∧ x = t + 1 ∧ y = t + 3 ∧ 2 * t + 3 ≤ d) ∨
  (f = 1 ∧ z = 3 ∧ b + t = d ∧ c + t + 1 = d ∧ x = t + 1 ∧ y = t + 2 ∧ 1 ≤ t ∧ 2 * t + 2 ≤ d) ∨
  (f = 2 ∧ z = 3 ∧ b + t = d ∧ c + t = d ∧ x = t + 1 ∧ y = t + 1 ∧ 1 ≤ t ∧ 2 * t + 1 ≤ d) ∨
  (f = 3 ∧ z = 1 ∧ b + t = d ∧ c + t = d ∧ x = t + 2 ∧ y = t + 2 ∧ 2 * t + 2 ≤ d) ∨
  (f = 4 ∧ z = 2 ∧ b + t = d ∧ c + t + 1 = d ∧ x = t + 2 ∧ y = t + 2 ∧ 2 * t + 2 ≤ d) ∨
  (f = 5 ∧ z = 2 ∧ b + t = d ∧ c + t = d ∧ x = t + 2 ∧ y = t + 1 ∧ 1 ≤ t ∧ 2 * t + 2 ≤ d)

theorem perm_mem : ∀ σ : Equiv.Perm (Fin 4), (σ 0, σ 1, σ 2, σ 3) ∈
    ([(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1),
    (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
    (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0),
    (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)] : List (Fin 4 × Fin 4 × Fin 4 × Fin 4)) := by
  decide +kernel

theorem fam_inj {d f t b c x y z g u b' c' x' y' z' : ℕ} (hd : 100 ≤ d)
    (h : Fam d f t b c x y z) (h' : Fam d g u b' c' x' y' z')
    (ht : 4 ≤ f → t ≤ 9) (hu : 4 ≤ g → u ≤ 9)
    (hr : MatRel (mkT d b c x y z) (mkT d b' c' x' y' z')) : f = g ∧ t = u := by
  obtain ⟨σ, hσ⟩ := hr
  have h1 := hσ 0 1
  have h2 := hσ 0 2
  have h3 := hσ 0 3
  have h4 := hσ 1 2
  have h5 := hσ 1 3
  have h6 := hσ 2 3
  unfold Fam at h h'
  have hp := perm_mem σ
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ |
    ⟨s0, s1, s2, s3⟩ <;>
    rw [s0, s1] at h1 <;> rw [s0, s2] at h2 <;> rw [s0, s3] at h3 <;> rw [s1, s2] at h4 <;>
    rw [s1, s3] at h5 <;> rw [s2, s3] at h6 <;>
    simp only [mkT, Matrix.cons_val] at h1 h2 h3 h4 h5 h6 <;> omega

theorem exists_perm_pair : ∀ i j : Fin 4, i ≠ j → ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
  decide +kernel

theorem pull_swap01 (a b c x y z : ℕ) :
    pull (mkT a b c x y z) (Equiv.swap 0 1) = mkT a x y b c z := by
  have s0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
  have s1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
  have s2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have s3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  funext i j
  fin_cases i <;> fin_cases j <;> simp [pull, s0, s1, s2, s3, mkT]

theorem pull_swap23 (a b c x y z : ℕ) :
    pull (mkT a b c x y z) (Equiv.swap 2 3) = mkT a c b y x z := by
  have s0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have s1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  have s2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
  have s3 : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
  funext i j
  fin_cases i <;> fin_cases j <;> simp [pull, s0, s1, s2, s3, mkT]

theorem pull_swap12 (a b c x y z : ℕ) :
    pull (mkT a b c x y z) (Equiv.swap 1 2) = mkT b a c x z y := by
  have s0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have s1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
  have s2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
  have s3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  funext i j
  fin_cases i <;> fin_cases j <;> simp [pull, s0, s1, s2, s3, mkT]

/-- Every quadruple of long edges is, after one of four relabellings, in a family or equal to
`(d, d, 2, 1)` with `z = 2`. -/
theorem fam_cover {d b c x y z : ℕ} (hd : 100 ≤ d) (hb : b ≤ d) (hc : c ≤ d) (hx : x ≤ d)
    (hy : y ≤ d) (hz : 1 ≤ z) (hs : b + c + x + y + z = 2 * d + 5)
    (t1 : d < b + x) (t2 : d < c + y) (t3 : z < b + c) (t4 : b < c + z) (t5 : c < b + z)
    (t6 : z < x + y) (t7 : x < y + z) (t8 : y < x + z) :
    ∃ b' c' x' y', ((b' = b ∧ c' = c ∧ x' = x ∧ y' = y) ∨ (b' = x ∧ c' = y ∧ x' = b ∧ y' = c) ∨
      (b' = c ∧ c' = b ∧ x' = y ∧ y' = x) ∨ (b' = y ∧ c' = x ∧ x' = c ∧ y' = b)) ∧
      ((∃ f t, Fam d f t b' c' x' y' z) ∨
        (b' = d ∧ c' = d ∧ x' = 2 ∧ y' = 1 ∧ z = 2)) := by
  have hz' : z = 1 ∨ z = 2 ∨ z = 3 := by omega
  have w1 : ∀ {b' c' x' y'}, (∃ f t, Fam d f t b' c' x' y' z) →
      ((∃ f t, Fam d f t b' c' x' y' z) ∨
        (b' = d ∧ c' = d ∧ x' = 2 ∧ y' = 1 ∧ z = 2)) := fun h => Or.inl h
  have k0 : ∀ {b' c' x' y'}, z = 3 → b' ≤ d → c' + 2 = b' → x' + b' = d + 1 → y' + b' = d + 3 →
      d + 3 ≤ 2 * b' → ∃ f t, Fam d f t b' c' x' y' z := by
    intro b' c' x' y' h0 h1 h2 h3 h4 h5
    exact ⟨0, d - b', Or.inl (by omega)⟩
  have k1 : ∀ {b' c' x' y'}, z = 3 → b' < d → c' + 1 = b' → x' + b' = d + 1 → y' + b' = d + 2 →
      d + 2 ≤ 2 * b' → ∃ f t, Fam d f t b' c' x' y' z := by
    intro b' c' x' y' h0 h1 h2 h3 h4 h5
    exact ⟨1, d - b', Or.inr (Or.inl (by omega))⟩
  have k2 : ∀ {b' c' x' y'}, z = 3 → b' < d → c' = b' → x' + b' = d + 1 → y' + b' = d + 1 →
      d + 1 ≤ 2 * b' → ∃ f t, Fam d f t b' c' x' y' z := by
    intro b' c' x' y' h0 h1 h2 h3 h4 h5
    exact ⟨2, d - b', Or.inr (Or.inr (Or.inl (by omega)))⟩
  have k3 : ∀ {b' c' x' y'}, z = 1 → b' ≤ d → c' = b' → x' + b' = d + 2 → y' + b' = d + 2 →
      d + 2 ≤ 2 * b' → ∃ f t, Fam d f t b' c' x' y' z := by
    intro b' c' x' y' h0 h1 h2 h3 h4 h5
    exact ⟨3, d - b', Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩
  have k4 : ∀ {b' c' x' y'}, z = 2 → b' ≤ d → c' + 1 = b' → x' + b' = d + 2 → y' + b' = d + 2 →
      d + 2 ≤ 2 * b' → ∃ f t, Fam d f t b' c' x' y' z := by
    intro b' c' x' y' h0 h1 h2 h3 h4 h5
    exact ⟨4, d - b', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))⟩
  have k5 : ∀ {b' c' x' y'}, z = 2 → b' ≤ d → c' = b' → x' + b' = d + 2 → y' + b' = d + 1 →
      d + 2 ≤ 2 * b' → ((∃ f t, Fam d f t b' c' x' y' z) ∨
        (b' = d ∧ c' = d ∧ x' = 2 ∧ y' = 1 ∧ z = 2)) := by
    intro b' c' x' y' h0 h1 h2 h3 h4 h5
    rcases h1.eq_or_lt with h6 | h6
    · exact Or.inr ⟨h6, h2.trans h6, by omega, by omega, h0⟩
    · exact Or.inl ⟨5, d - b', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))⟩
  have o1 : ∀ {p q r s : Prop}, p → p ∨ q ∨ r ∨ s := fun h => Or.inl h
  have o2 : ∀ {p q r s : Prop}, q → p ∨ q ∨ r ∨ s := fun h => Or.inr (Or.inl h)
  have o3 : ∀ {p q r s : Prop}, r → p ∨ q ∨ r ∨ s := fun h => Or.inr (Or.inr (Or.inl h))
  have o4 : ∀ {p q r s : Prop}, s → p ∨ q ∨ r ∨ s := fun h => Or.inr (Or.inr (Or.inr h))
  rcases hz' with hz | hz | hz
  · have e1 : c = b := by omega
    have e2 : y = x := by omega
    have e3 : b + x = d + 2 := by omega
    rcases le_total x b with h | h
    · exact ⟨b, c, x, y, o1 ⟨rfl, rfl, rfl, rfl⟩,
        w1 (k3 hz hb e1 (by omega) (by omega) (by omega))⟩
    · exact ⟨x, y, b, c, o2 ⟨rfl, rfl, rfl, rfl⟩,
        w1 (k3 hz hx e2 (by omega) (by omega) (by omega))⟩
  · have e : (b + x = d + 2 ∧ c = b ∧ y + 1 = x) ∨ (b + x = d + 2 ∧ c + 1 = b ∧ y = x) ∨
        (c + y = d + 2 ∧ b = c ∧ x + 1 = y) ∨ (c + y = d + 2 ∧ b + 1 = c ∧ x = y) := by omega
    rcases e with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · rcases le_or_gt (d + 2) (2 * b) with h | h
      · exact ⟨b, c, x, y, o1 ⟨rfl, rfl, rfl, rfl⟩, k5 hz hb e2 (by omega) (by omega) h⟩
      · exact ⟨x, y, b, c, o2 ⟨rfl, rfl, rfl, rfl⟩,
          w1 (k4 hz hx e3 (by omega) (by omega) (by omega))⟩
    · rcases le_or_gt (d + 2) (2 * b) with h | h
      · exact ⟨b, c, x, y, o1 ⟨rfl, rfl, rfl, rfl⟩, w1 (k4 hz hb e2 (by omega) (by omega) h)⟩
      · exact ⟨x, y, b, c, o2 ⟨rfl, rfl, rfl, rfl⟩,
          k5 hz hx e3 (by omega) (by omega) (by omega)⟩
    · rcases le_or_gt (d + 2) (2 * c) with h | h
      · exact ⟨c, b, y, x, o3 ⟨rfl, rfl, rfl, rfl⟩, k5 hz hc e2 (by omega) (by omega) h⟩
      · exact ⟨y, x, c, b, o4 ⟨rfl, rfl, rfl, rfl⟩,
          w1 (k4 hz hy e3 (by omega) (by omega) (by omega))⟩
    · rcases le_or_gt (d + 2) (2 * c) with h | h
      · exact ⟨c, b, y, x, o3 ⟨rfl, rfl, rfl, rfl⟩, w1 (k4 hz hc e2 (by omega) (by omega) h)⟩
      · exact ⟨y, x, c, b, o4 ⟨rfl, rfl, rfl, rfl⟩,
          k5 hz hy e3 (by omega) (by omega) (by omega)⟩
  · have e1 : b + x = d + 1 := by omega
    have e2 : c + y = d + 1 := by omega
    have e : c = b ∨ c + 1 = b ∨ c + 2 = b ∨ b + 1 = c ∨ b + 2 = c := by omega
    rcases e with e | e | e | e | e
    · rcases le_or_gt (d + 1) (2 * b) with h | h
      · exact ⟨b, c, x, y, o1 ⟨rfl, rfl, rfl, rfl⟩,
          w1 (k2 hz (by omega) e (by omega) (by omega) h)⟩
      · exact ⟨x, y, b, c, o2 ⟨rfl, rfl, rfl, rfl⟩,
          w1 (k2 hz (by omega) (by omega) (by omega) (by omega) (by omega))⟩
    · rcases le_or_gt (d + 2) (2 * b) with h | h
      · exact ⟨b, c, x, y, o1 ⟨rfl, rfl, rfl, rfl⟩,
          w1 (k1 hz (by omega) e (by omega) (by omega) h)⟩
      · exact ⟨y, x, c, b, o4 ⟨rfl, rfl, rfl, rfl⟩,
          w1 (k1 hz (by omega) (by omega) (by omega) (by omega) (by omega))⟩
    · rcases le_or_gt (d + 3) (2 * b) with h | h
      · exact ⟨b, c, x, y, o1 ⟨rfl, rfl, rfl, rfl⟩,
          w1 (k0 hz (by omega) e (by omega) (by omega) h)⟩
      · exact ⟨y, x, c, b, o4 ⟨rfl, rfl, rfl, rfl⟩,
          w1 (k0 hz (by omega) (by omega) (by omega) (by omega) (by omega))⟩
    · rcases le_or_gt (d + 2) (2 * c) with h | h
      · exact ⟨c, b, y, x, o3 ⟨rfl, rfl, rfl, rfl⟩,
          w1 (k1 hz (by omega) e (by omega) (by omega) h)⟩
      · exact ⟨x, y, b, c, o2 ⟨rfl, rfl, rfl, rfl⟩,
          w1 (k1 hz (by omega) (by omega) (by omega) (by omega) (by omega))⟩
    · rcases le_or_gt (d + 3) (2 * c) with h | h
      · exact ⟨c, b, y, x, o3 ⟨rfl, rfl, rfl, rfl⟩,
          w1 (k0 hz (by omega) e (by omega) (by omega) h)⟩
      · exact ⟨x, y, b, c, o2 ⟨rfl, rfl, rfl, rfl⟩,
          w1 (k0 hz (by omega) (by omega) (by omega) (by omega) (by omega))⟩

/-- The Cayley-Menger value of the six families. -/
def famW (f : ℕ) (d t : ℤ) : ℤ :=
  match f with
  | 0 => 40 * d ^ 2 * t + 19 * d ^ 2 - 40 * d * t ^ 2 - 100 * d * t - 36 * d - 20 * t ^ 2
      - 60 * t - 29
  | 1 => 64 * d ^ 2 * t - 4 * d ^ 2 - 64 * d * t ^ 2 - 96 * d * t - 20 * d - 32 * t ^ 2
      - 64 * t - 25
  | 2 => 9 * (8 * d ^ 2 * t - 5 * d ^ 2 - 8 * d * t ^ 2 - 4 * d * t - 4 * t ^ 2 - 4 * t - 1)
  | 3 => 16 * d ^ 2 * t + 15 * d ^ 2 - 16 * d * t ^ 2 - 16 * d * t - 16 * t ^ 2 - 32 * t - 16
  | 4 => -4 * d ^ 2 * t ^ 2 + 32 * d ^ 2 * t + 32 * d ^ 2 + 8 * d * t ^ 3 - 12 * d * t ^ 2
      - 40 * d * t - 16 * d - 4 * t ^ 4 - 20 * t ^ 3 - 65 * t ^ 2 - 100 * t - 52
  | _ => -4 * d ^ 2 * t ^ 2 + 36 * d ^ 2 * t + 15 * d ^ 2 + 8 * d * t ^ 3 - 24 * d * t ^ 2
      - 22 * d * t - 4 * t ^ 4 - 12 * t ^ 3 - 41 * t ^ 2 - 48 * t - 16

theorem good_fam {d f t b c x y z : ℕ} (hd : 100 ≤ d) (h : Fam d f t b c x y z) :
    Good (mkT d b c x y z) ↔ 0 < famW f d t := by
  have h1 : d < b + x ∧ b < d + x ∧ x < d + b := by unfold Fam at h; omega
  have h2 : cm ((d : ℤ) ^ 2) ((z : ℤ) ^ 2) ((b : ℤ) ^ 2) ((y : ℤ) ^ 2) ((c : ℤ) ^ 2)
      ((x : ℤ) ^ 2) = famW f d t := by
    unfold Fam at h
    rcases h with h | h | h | h | h | h <;> obtain ⟨rfl, rfl, h3, h4, rfl, rfl, h5⟩ := h
    · have e1 : (b : ℤ) = d - t := by omega
      have e2 : (c : ℤ) = d - t - 2 := by omega
      rw [e1, e2]; simp only [famW, cm]; push_cast; ring
    · have e1 : (b : ℤ) = d - t := by omega
      have e2 : (c : ℤ) = d - t - 1 := by omega
      rw [e1, e2]; simp only [famW, cm]; push_cast; ring
    · have e1 : (b : ℤ) = d - t := by omega
      have e2 : (c : ℤ) = d - t := by omega
      rw [e1, e2]; simp only [famW, cm]; push_cast; ring
    · have e1 : (b : ℤ) = d - t := by omega
      have e2 : (c : ℤ) = d - t := by omega
      rw [e1, e2]; simp only [famW, cm]; push_cast; ring
    · have e1 : (b : ℤ) = d - t := by omega
      have e2 : (c : ℤ) = d - t - 1 := by omega
      rw [e1, e2]; simp only [famW, cm]; push_cast; ring
    · have e1 : (b : ℤ) = d - t := by omega
      have e2 : (c : ℤ) = d - t := by omega
      rw [e1, e2]; simp only [famW, cm]; push_cast; ring
  rw [← h2]
  exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩

theorem famW_pos {f : ℕ} {d t : ℤ} (hf : f ≤ 3) (hd : 1110 ≤ d) (ht : 0 ≤ t)
    (ht' : f = 1 ∨ f = 2 → 1 ≤ t) (h2 : 2 * t + 1 ≤ d) : 0 < famW f d t := by
  have hA : 0 ≤ t * (d - 2 * t - 1) := mul_nonneg ht (by linarith)
  have hB : 0 ≤ d * (t * (d - 2 * t - 1)) := mul_nonneg (by linarith) hA
  have hdd : 0 ≤ d * (d - 1110) := mul_nonneg (by linarith) (by linarith)
  have hdt : 0 ≤ d * t := mul_nonneg (by linarith) ht
  have hdd' : 0 ≤ (d * t) * (d - 1110) := mul_nonneg hdt (by linarith)
  interval_cases f
  · simp only [famW]; nlinarith
  · have h1 := ht' (Or.inl rfl)
    have h3 : 0 ≤ d * d * (t - 1) := mul_nonneg (by positivity) (by linarith)
    simp only [famW]; nlinarith
  · have h1 := ht' (Or.inr rfl)
    have h3 : 0 ≤ d * d * (t - 1) := mul_nonneg (by positivity) (by linarith)
    have h4 : 0 ≤ (t - 1) * (d - 2 * t - 1) := mul_nonneg (by linarith) (by linarith)
    have h5 : 0 ≤ d * ((t - 1) * (d - 2 * t - 1)) := mul_nonneg (by linarith) h4
    simp only [famW]; nlinarith
  · simp only [famW]; nlinarith

theorem famW4_pos {d t : ℤ} (hd : 1110 ≤ d) (ht : 0 ≤ t) (ht' : t ≤ 8) : 0 < famW 4 d t := by
  simp only [famW]; interval_cases t <;> nlinarith

theorem famW5_pos {d t : ℤ} (hd : 1110 ≤ d) (ht : 1 ≤ t) (ht' : t ≤ 9) : 0 < famW 5 d t := by
  simp only [famW]; interval_cases t <;> nlinarith

theorem famW4_nonpos {d t : ℤ} (hd : 1111 ≤ d) (ht : 9 ≤ t) (h2 : 2 * t + 2 ≤ d) :
    famW 4 d t ≤ 0 := by
  rcases lt_or_ge t 34 with h | h
  · simp only [famW]; interval_cases t <;> nlinarith
  · have h3 : d ≤ 2 * (d - t) := by linarith
    have h4 : (t * d) ^ 2 ≤ (t * (2 * (d - t))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h3 (by linarith)) 2
    have h5 : 0 ≤ d ^ 2 * (t * (t - 34)) :=
      mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
    have h6 : 0 ≤ d ^ 2 * (t - 34) := mul_nonneg (by positivity) (by linarith)
    have h7 : 0 ≤ d * t ^ 2 := by positivity
    have h8 : 0 ≤ d * t := by positivity
    have h9 : 0 ≤ t ^ 3 := by positivity
    simp only [famW]; nlinarith

theorem famW5_nonpos {d t : ℤ} (hd : 1110 ≤ d) (ht : 10 ≤ t) (h2 : 2 * t + 2 ≤ d) :
    famW 5 d t ≤ 0 := by
  rcases lt_or_ge t 38 with h | h
  · simp only [famW]; interval_cases t <;> nlinarith
  · have h3 : d ≤ 2 * (d - t) := by linarith
    have h4 : (t * d) ^ 2 ≤ (t * (2 * (d - t))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h3 (by linarith)) 2
    have h5 : 0 ≤ d ^ 2 * (t * (t - 38)) :=
      mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
    have h6 : 0 ≤ d ^ 2 * (t - 38) := mul_nonneg (by positivity) (by linarith)
    have h7 : 0 ≤ d * t ^ 2 := by positivity
    have h8 : 0 ≤ d * t := by positivity
    have h9 : 0 ≤ t ^ 3 := by positivity
    simp only [famW]; nlinarith

theorem famW4_at (t : ℤ) (ht : 0 ≤ t) (h2 : 2 * t + 2 ≤ 1110) :
    0 < famW 4 1110 t ↔ t ≤ 9 := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    rcases lt_or_ge t 34 with h' | h'
    · simp only [famW] at h; interval_cases t <;> norm_num at h
    · have h4 : (t * 1110) ^ 2 ≤ (t * (2 * (1110 - t))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) 2
      have h5 : 0 ≤ t * (t - 34) := mul_nonneg (by linarith) (by linarith)
      have h9 : 0 ≤ t ^ 3 := by positivity
      simp only [famW] at h; nlinarith
  · intro h
    simp only [famW]; interval_cases t <;> norm_num

/-- Largest parameter of each family. -/
def hiT (d T f : ℕ) : ℕ :=
  if f = 0 then (d - 3) / 2 else if f = 1 then (d - 2) / 2 else if f = 2 then (d - 1) / 2
  else if f = 3 then (d - 2) / 2 else if f = 4 then T else 9

/-- Smallest parameter of each family. -/
def loT (f : ℕ) : ℕ := if f = 1 ∨ f = 2 ∨ f = 5 then 1 else 0

/-- Candidate family and parameter pairs for longest edge `d`, with upper cutoff `T` for
family `4`. -/
def thinParams (d T : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range 6).sigma fun f => Finset.Icc (loT f) (hiT d T f)

/-- The six lengths belonging to a parameter. -/
def thinMat (d : ℕ) (w : Σ _ : ℕ, ℕ) : Mat :=
  mkT d (d - w.2) (d - w.2 - if w.1 = 0 then 2 else if w.1 = 1 ∨ w.1 = 4 then 1 else 0)
    (w.2 + if w.1 ≤ 2 then 1 else 2)
    (w.2 + if w.1 = 0 then 3 else if w.1 = 2 ∨ w.1 = 5 then 1 else 2)
    (if w.1 ≤ 2 then 3 else if w.1 = 3 then 1 else 2)

theorem thinParams_le {d T f t : ℕ} (hT : T ≤ 9) (hw : ⟨f, t⟩ ∈ thinParams d T) (hf : 4 ≤ f) :
    t ≤ 9 := by
  simp only [thinParams, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hw
  obtain ⟨h1, h2, h3⟩ := hw
  interval_cases f <;> simp [hiT] at h3 <;> omega

theorem thinMat_fam {d T : ℕ} (hd : 100 ≤ d) (hT : T ≤ 9) {w : Σ _ : ℕ, ℕ}
    (hw : w ∈ thinParams d T) :
    ∃ b c x y z, thinMat d w = mkT d b c x y z ∧ Fam d w.1 w.2 b c x y z := by
  obtain ⟨f, t⟩ := w
  simp only [thinParams, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hw
  obtain ⟨h1, h2, h3⟩ := hw
  refine ⟨_, _, _, _, _, rfl, ?_⟩
  unfold Fam
  interval_cases f <;> simp [loT, hiT] at h2 h3 ⊢ <;> omega

theorem fam_mem {d T f t b c x y z : ℕ} (h : Fam d f t b c x y z) (h4 : f = 4 → t ≤ T)
    (h5 : f = 5 → t ≤ 9) :
    ⟨f, t⟩ ∈ thinParams d T ∧ thinMat d ⟨f, t⟩ = mkT d b c x y z := by
  unfold Fam at h
  simp only [thinParams, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
  rcases h with h | h | h | h | h | h <;> obtain ⟨rfl, rfl, h1, h2, rfl, rfl, h3⟩ := h <;>
    simp [loT, hiT, thinMat] at h4 h5 ⊢ <;> refine ⟨by omega, ?_⟩ <;> congr 1 <;> omega

theorem thinParams_card {d T : ℕ} (hd : 100 ≤ d) : (thinParams d T).card = 2 * d + 7 + T := by
  simp [thinParams, Finset.card_sigma, Finset.sum_range_succ, loT, hiT]
  omega

theorem compl_mkT_mem {d b c x y z : ℕ} (hd : 100 ≤ d) (hb : b ≤ d) (hc : c ≤ d) (hx : x ≤ d)
    (hy : y ≤ d) (hz : z ≤ d) (hb' : 1 ≤ b) (hc' : 1 ≤ c) (hx' : 1 ≤ x) (hy' : 1 ≤ y)
    (hz' : 1 ≤ z) (hs : b + c + x + y + z = 2 * d + 5) (hg : Good (mkT d b c x y z)) :
    compl d (mkT d b c x y z) ∈ realDef d (3 * d - 5) := by
  have e : compl d (mkT d b c x y z) = mkT 0 (d - b) (d - c) (d - x) (d - y) (d - z) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [compl, mkT]
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    refine ⟨?_, ?_, ?_, ⟨0, 1, by decide, rfl⟩⟩
    · intro i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i; fin_cases i <;> rfl
    · simp [mkT]; omega
  · rw [e]
    intro i j; fin_cases i <;> fin_cases j <;> simp [mkT] <;> omega
  · rw [compl_compl]
    · exact hg
    · intro i; fin_cases i <;> rfl
    · intro i j; fin_cases i <;> fin_cases j <;> simp [mkT] <;> omega

theorem compl_pull (d : ℕ) (e : Mat) (σ : Equiv.Perm (Fin 4)) :
    compl d (pull e σ) = pull (compl d e) σ := by
  funext i j; simp only [compl, pull, σ.injective.eq_iff]

/-- The thin count, given the cut-off `T` of the fifth family. -/
theorem thin_count {d T : ℕ} (hd : 1110 ≤ d) (hT : T ≤ 9)
    (hW : ∀ t : ℕ, 2 * t + 2 ≤ d → (0 < famW 4 d t ↔ t ≤ T)) :
    tetraCount d (3 * d + 5) = 2 * d + 7 + T := by
  have hd' : (1110 : ℤ) ≤ d := by exact_mod_cast hd
  rw [show 3 * d + 5 = 6 * d - (3 * d - 5) by omega, tetraCount_eq (by omega),
    ← thinParams_card (T := T) (by omega : 100 ≤ d)]
  have hG : ∀ f t b c x y z, Fam d f t b c x y z →
      (Good (mkT d b c x y z) ↔ (f = 4 → t ≤ T) ∧ (f = 5 → t ≤ 9)) := by
    intro f t b c x y z h
    rw [good_fam (by omega) h]
    have h' := h
    unfold Fam at h'
    have hf : f ≤ 3 ∨ f = 4 ∨ f = 5 := by omega
    rcases hf with hf | rfl | rfl
    · exact iff_of_true (famW_pos hf hd' (by omega) (by omega) (by omega)) (by omega)
    · rw [hW t (by omega)]; omega
    · constructor
      · intro h1
        refine ⟨by omega, fun _ => ?_⟩
        by_contra hn
        have := famW5_nonpos hd' (t := t) (by omega) (by omega)
        omega
      · intro h1
        exact famW5_pos hd' (by omega) (by have := h1.2 rfl; omega)
  have hdiag : ∀ b c x y z : ℕ, ∀ i, mkT d b c x y z i i = 0 := by
    intro b c x y z i; fin_cases i <;> rfl
  have hcc : ∀ w ∈ thinParams d T, compl d (compl d (thinMat d w)) = thinMat d w := by
    intro w hw
    obtain ⟨b, c, x, y, z, h1, h2⟩ := thinMat_fam (by omega) hT hw
    rw [h1]
    refine compl_compl (hdiag _ _ _ _ _) ?_
    unfold Fam at h2
    intro i j; fin_cases i <;> fin_cases j <;> simp [mkT] <;> omega
  have hinj : ∀ w ∈ thinParams d T, ∀ w' ∈ thinParams d T,
      MatRel (compl d (thinMat d w)) (compl d (thinMat d w')) → w = w' := by
    intro w hw w' hw' h
    have hq := compl_rel (d := d) h
    rw [hcc w hw, hcc w' hw'] at hq
    obtain ⟨b, c, x, y, z, h1, h2⟩ := thinMat_fam (by omega) hT hw
    obtain ⟨b', c', x', y', z', h1', h2'⟩ := thinMat_fam (by omega) hT hw'
    rw [h1, h1'] at hq
    obtain ⟨f, t⟩ := w
    obtain ⟨g, u⟩ := w'
    have b1 : 4 ≤ f → t ≤ 9 := thinParams_le hT hw
    have b2 : 4 ≤ g → u ≤ 9 := thinParams_le hT hw'
    obtain ⟨e1, e2⟩ := fam_inj (by omega) h2 h2' b1 b2 hq
    simp only at e1 e2
    rw [e1, e2]
  classical
  rw [orbitCount_eq_card ((thinParams d T).image fun w => compl d (thinMat d w)) ?_ ?_ ?_,
    Finset.card_image_of_injOn]
  · intro w hw w' hw' h
    exact hinj w hw w' hw' (by simp only at h; rw [h]; exact MatRel.refl _)
  · intro m hm
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨b, c, x, y, z, h1, h2⟩ := thinMat_fam (by omega) hT hw
    rw [h1]
    have hw2 := hw
    obtain ⟨f, t⟩ := w
    simp only [thinParams, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc, hiT] at hw2
    have hg := (hG _ _ _ _ _ _ _ h2).2 (by
      constructor <;> intro hf <;> simp only at hf <;> subst hf <;> simp at hw2 <;> simp <;> omega)
    unfold Fam at h2
    exact compl_mkT_mem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hg
  · intro e he
    obtain ⟨i, j, hij, h0⟩ := he.1.exists_zero
    obtain ⟨ρ, r0, r1⟩ := exists_perm_pair i j hij
    have hall : ∀ σ, pull (pull e ρ) σ ∈ realDef d (3 * d - 5) := fun σ =>
      realDef_rel (by omega) (MatRel.symm ⟨ρ * σ, fun _ _ => rfl⟩) he
    have he' : pull e ρ ∈ realDef d (3 * d - 5) := hall 1
    have h01 : pull e ρ 0 1 = 0 := by simp only [pull, r0, r1, h0]
    have hrel : MatRel (pull e ρ) e := ⟨ρ, fun _ _ => rfl⟩
    generalize pull e ρ = e' at he' h01 hall hrel
    have hsum := compl_sum he'.1 he'.2.1
    have hle : ∀ i j, compl d e' i j ≤ d := fun i j => compl_le i j
    have hge : ∀ i j, i ≠ j → 1 ≤ compl d e' i j := fun i j hij => by
      rw [compl_ne hij]; have := he'.2.1 i j; omega
    have hm : compl d e' = mkT d (compl d e' 0 2) (compl d e' 0 3) (compl d e' 1 2)
        (compl d e' 1 3) (compl d e' 2 3) := by
      have h := eq_mkT (e := compl d e') (fun i j => by
        simp only [compl, he'.1.symm i j, eq_comm]) (fun i => by simp [compl])
      rw [compl_ne (by decide : (0 : Fin 4) ≠ 1), h01, Nat.sub_zero] at h
      exact h
    have hgood : ∀ σ, Good (pull (compl d e') σ) := fun σ => by
      rw [← compl_pull]; exact (hall σ).2.2
    have u1 : compl d e' 0 1 = d := by rw [compl_ne (by decide), h01, Nat.sub_zero]
    have b1 := hle 0 2
    have b2 := hle 0 3
    have b3 := hle 1 2
    have b4 := hle 1 3
    have b5 := hge 2 3 (by decide)
    generalize compl d e' 0 2 = b at *
    generalize compl d e' 0 3 = c at *
    generalize compl d e' 1 2 = x at *
    generalize compl d e' 1 3 = y at *
    generalize compl d e' 2 3 = z at *
    rw [hm] at hgood
    have g1 := (hgood 1).1
    have g2 := (hgood (Equiv.swap 2 3)).1
    have g3 := (hgood (Equiv.swap 1 3)).1
    have g4 := (hgood (Equiv.swap 0 3)).1
    have q0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by decide
    have q1 : Equiv.swap (1 : Fin 4) 3 1 = 3 := by decide
    have q2 : Equiv.swap (1 : Fin 4) 3 2 = 2 := by decide
    have q0' : Equiv.swap (0 : Fin 4) 3 0 = 3 := by decide
    have q1' : Equiv.swap (0 : Fin 4) 3 1 = 1 := by decide
    have q2' : Equiv.swap (0 : Fin 4) 3 2 = 2 := by decide
    rw [pull_swap23] at g2
    simp only [pull, q0, q1, q2, q0', q1', q2', Equiv.Perm.coe_one, id_eq, mkT,
      Matrix.cons_val] at g1 g2 g3 g4
    -- it suffices to find a family member
    suffices h : ∃ w ∈ thinParams d T, MatRel (thinMat d w) (mkT d b c x y z) by
      obtain ⟨w, hw, h⟩ := h
      refine ⟨_, Finset.mem_image_of_mem _ hw, ?_⟩
      have h' := compl_rel (d := d) h
      rw [← hm, compl_compl he'.1.diag fun i j => (he'.2.1 i j).le] at h'
      exact h'.trans hrel
    obtain ⟨b', c', x', y', h1, h2⟩ := fam_cover (by omega : 100 ≤ d) b1 b2 b3 b4 b5
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have hσ : ∃ σ, pull (mkT d b c x y z) σ = mkT d b' c' x' y' z := by
      rcases h1 with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ |
        ⟨e1, e2, e3, e4⟩ <;> rw [e1, e2, e3, e4]
      · exact ⟨1, rfl⟩
      · exact ⟨_, pull_swap01 _ _ _ _ _ _⟩
      · exact ⟨_, pull_swap23 _ _ _ _ _ _⟩
      · refine ⟨Equiv.swap 0 1 * Equiv.swap 2 3, ?_⟩
        change pull (pull (mkT d b c x y z) (Equiv.swap 0 1)) (Equiv.swap 2 3) = _
        rw [pull_swap01, pull_swap23]
    obtain ⟨σ, hσ⟩ := hσ
    have hg := hgood σ
    rw [hσ] at hg
    have hr : MatRel (mkT d b' c' x' y' z) (mkT d b c x y z) := by
      rw [← hσ]; exact ⟨σ, fun _ _ => rfl⟩
    rcases h2 with ⟨f, t, hF⟩ | ⟨e1, e2, rfl, rfl, rfl⟩
    · obtain ⟨k1, k2⟩ := fam_mem (T := T) hF ((hG _ _ _ _ _ _ _ hF).1 hg).1
        ((hG _ _ _ _ _ _ _ hF).1 hg).2
      exact ⟨_, k1, by rw [k2]; exact hr⟩
    · obtain ⟨k1, k2⟩ := fam_mem (T := T) (d := d) (f := 3) (t := 0) (b := d) (c := d)
        (x := 2) (y := 2) (z := 1) (by unfold Fam; omega) (by omega) (by omega)
      refine ⟨_, k1, ?_⟩
      rw [e1, e2] at hr
      rw [k2]
      refine MatRel.trans ⟨Equiv.swap 1 2, fun i j => ?_⟩ hr
      have := pull_swap12 d d d 2 1 2
      exact (congrFun (congrFun this i) j).symm
  · intro m hm m' hm' h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hm'
    rw [hinj w hw w' hw' h]

/-- Formula (4.10) for `d ≥ 1111`. -/
theorem tetraCount_thin {d : ℕ} (hd : 1111 ≤ d) : tetraCount d (3 * d + 5) = 2 * d + 15 := by
  rw [thin_count (T := 8) (by omega) (by omega)]
  intro t ht
  constructor
  · intro h
    by_contra hn
    have := famW4_nonpos (d := d) (t := t) (by omega) (by omega) (by omega)
    omega
  · intro h
    exact famW4_pos (by omega) (by omega) (by omega)

/-- At `d = 1110` the count is one more than formula (4.10) says. -/
theorem tetraCount_thin_1110 : tetraCount 1110 (3 * 1110 + 5) = 2 * 1110 + 16 := by
  rw [thin_count (T := 9) (by omega) (by omega)]
  intro t ht
  have := famW4_at t (by omega) (by omega)
  rw [show ((1110 : ℕ) : ℤ) = 1110 from rfl, this]
  omega

end EastHendriksenParkTetrahedra
