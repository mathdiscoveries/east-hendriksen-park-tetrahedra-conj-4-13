/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EastHendriksenParkTetrahedra.Burnside

/-!
# Longest edge `29`, edge sum `146`

Exactly three deficit orbits with sum `28` are not realizable for `d = 29`.
-/

@[expose] public section

namespace EastHendriksenParkTetrahedra

/-- Bounded conjunction over `0, …, n`. -/
def allLe : ℕ → (ℕ → Bool) → Bool
  | 0, f => f 0
  | n + 1, f => f (n + 1) && allLe n f

theorem allLe_iff {n : ℕ} {f : ℕ → Bool} : allLe n f = true ↔ ∀ i ≤ n, f i = true := by
  induction n with
  | zero => simp [allLe]
  | succ n ih =>
    simp only [allLe, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.le_succ_iff.1 hi with h | h
      · exact h2 i h
      · rw [h]; exact h1
    · intro h
      exact ⟨h _ le_rfl, fun i hi => h i (by omega)⟩

/-- Positivity of the Cayley-Menger value over the natural numbers. -/
def cmPos (a₁ a₂ b₁ b₂ c₁ c₂ : ℕ) : Bool :=
  Nat.blt (a₁ * a₂ * (a₁ + a₂) + b₁ * b₂ * (b₁ + b₂) + c₁ * c₂ * (c₁ + c₂)
      + (a₁ * b₁ * c₂ + a₁ * c₁ * b₂ + b₁ * c₁ * a₂ + c₂ * b₂ * a₂))
    (a₁ * a₂ * (b₁ + b₂ + c₁ + c₂) + b₁ * b₂ * (a₁ + a₂ + c₁ + c₂)
      + c₁ * c₂ * (a₁ + a₂ + b₁ + b₂))

/-- If the test `cmPos` succeeds, then `cm` is positive over the integers. -/
theorem cmPos_iff {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ} (h : cmPos a₁ a₂ b₁ b₂ c₁ c₂ = true) :
    0 < cm (a₁ : ℤ) a₂ b₁ b₂ c₁ c₂ := by
  rw [cmPos, Nat.blt_eq] at h
  have h1 := h
  zify at h1
  unfold cm
  linarith

/-- The labellings with first label zero and sum `28` whose complement is flat or
not realizable. -/
def pawLabels (a b c x y : ℕ) : Bool :=
  (Nat.beq (c + x + y) 0 && Nat.ble 12 a && Nat.ble 12 b) ||
  (Nat.beq (b + x + y) 0 && Nat.ble 12 a && Nat.ble 12 c) ||
  (Nat.beq (b + c + x) 0 && Nat.ble 12 a && Nat.ble 12 y) ||
  (Nat.beq (a + c + y) 0 && Nat.ble 12 b && Nat.ble 12 x) ||
  (Nat.beq (a + c + x) 0 && Nat.ble 12 b && Nat.ble 12 y) ||
  (Nat.beq (a + b + y) 0 && Nat.ble 12 c && Nat.ble 12 x) ||
  (Nat.beq (a + b + x) 0 && Nat.ble 12 c && Nat.ble 12 y) ||
  (Nat.beq (a + b + c) 0 && Nat.ble 12 x && Nat.ble 12 y)

/-- One labelling is realizable or a paw. -/
def test29 (a b c x y : ℕ) : Bool :=
  cmPos 841 ((29 - y) * (29 - y)) ((29 - a) * (29 - a)) ((29 - x) * (29 - x))
    ((29 - b) * (29 - b)) ((29 - c) * (29 - c)) || pawLabels a b c x y

theorem test29_all : allLe 28 (fun a => allLe (28 - a) fun b => allLe (28 - a - b) fun c =>
    allLe (28 - a - b - c) fun x => test29 a b c x (28 - a - b - c - x)) = true := by
  decide +kernel

/-- The three paws. -/
def paws29 : Finset Mat := {mk6 0 0 0 0 14 14, mk6 0 0 0 0 13 15, mk6 0 0 0 0 12 16}

theorem paws29_rel : ∀ u ∈ Finset.Icc 12 16,
    (∃ c ∈ paws29, ∃ σ : Equiv.Perm (Fin 4), ∀ i j, c i j = mk6 0 u (28 - u) 0 0 0 (σ i) (σ j)) ∧
    (∃ c ∈ paws29, ∃ σ : Equiv.Perm (Fin 4), ∀ i j, c i j = mk6 0 u 0 (28 - u) 0 0 (σ i) (σ j)) ∧
    (∃ c ∈ paws29, ∃ σ : Equiv.Perm (Fin 4), ∀ i j, c i j = mk6 0 u 0 0 0 (28 - u) (σ i) (σ j)) ∧
    (∃ c ∈ paws29, ∃ σ : Equiv.Perm (Fin 4), ∀ i j, c i j = mk6 0 0 u 0 (28 - u) 0 (σ i) (σ j)) ∧
    (∃ c ∈ paws29, ∃ σ : Equiv.Perm (Fin 4), ∀ i j, c i j = mk6 0 0 u 0 0 (28 - u) (σ i) (σ j)) ∧
    (∃ c ∈ paws29, ∃ σ : Equiv.Perm (Fin 4), ∀ i j, c i j = mk6 0 0 0 u (28 - u) 0 (σ i) (σ j)) ∧
    (∃ c ∈ paws29, ∃ σ : Equiv.Perm (Fin 4), ∀ i j, c i j = mk6 0 0 0 u 0 (28 - u) (σ i) (σ j)) ∧
    (∃ c ∈ paws29, ∃ σ : Equiv.Perm (Fin 4), ∀ i j, c i j = mk6 0 0 0 0 u (28 - u) (σ i) (σ j)) := by
  decide +kernel

theorem paws29_mem : ∀ c ∈ paws29, IsDeficit 28 c ∧ c ∉ realDef 29 28 := by
  have h1 : ∀ c ∈ paws29, (∀ i j, c i j = c j i) ∧ (∀ i, c i i = 0) ∧
      (c 0 1 + c 0 2 + c 0 3 + c 1 2 + c 1 3 + c 2 3 = 28) ∧ c 0 1 = 0 := by decide +kernel
  have h2 : ∀ c ∈ paws29, ¬0 < cm ((compl 29 c 0 1 : ℤ) ^ 2) ((compl 29 c 2 3 : ℤ) ^ 2)
      ((compl 29 c 0 2 : ℤ) ^ 2) ((compl 29 c 1 3 : ℤ) ^ 2) ((compl 29 c 0 3 : ℤ) ^ 2)
      ((compl 29 c 1 2 : ℤ) ^ 2) := by
    unfold cm; decide +kernel
  intro c hc
  obtain ⟨a, b, s, z⟩ := h1 c hc
  exact ⟨⟨a, b, s, 0, 1, by decide, z⟩, fun h => h2 c hc h.2.2.2⟩

theorem paws29_inj : ∀ c ∈ paws29, ∀ c' ∈ paws29,
    (∃ σ : Equiv.Perm (Fin 4), ∀ i j, c i j = c' (σ i) (σ j)) → c = c' := by
  decide +kernel

theorem exists_perm_pair' :
    ∀ i j : Fin 4, i ≠ j → ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
  decide +kernel

theorem mem_or_paw {e : Mat} (he : IsDeficit 28 e) (h01 : e 0 1 = 0) :
    e ∈ realDef 29 28 ∨ ∃ c ∈ paws29, MatRel c e := by
  have hs := he.sum_eq
  have hem := eq_mk6 he.symm he.diag
  rw [h01] at hs hem
  have ht := allLe_iff.1 (allLe_iff.1 (allLe_iff.1 (allLe_iff.1 test29_all (e 0 2) (by omega))
    (e 0 3) (by omega)) (e 1 2) (by omega)) (e 1 3) (by omega)
  rw [show 28 - e 0 2 - e 0 3 - e 1 2 - e 1 3 = e 2 3 by omega] at ht
  rw [test29, Bool.or_eq_true] at ht
  rcases ht with ht | ht
  · left
    have hlt : ∀ i j, e i j < 29 := fun i j => by have := he.le i j; omega
    refine ⟨he, hlt, ⟨?_, ?_⟩⟩
    · rw [compl_ne (by decide), compl_ne (by decide), compl_ne (by decide)]
      omega
    · have h1 := cmPos_iff ht
      rw [compl_ne (by decide), compl_ne (by decide), compl_ne (by decide), compl_ne (by decide),
        compl_ne (by decide), compl_ne (by decide), h01]
      push_cast at h1 ⊢
      simp only [pow_two]
      exact h1
  · right
    rw [hem]
    clear hem he h01
    generalize e 0 2 = a at *
    generalize e 0 3 = b at *
    generalize e 1 2 = c at *
    generalize e 1 3 = x at *
    generalize e 2 3 = y at *
    simp only [pawLabels, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at ht
    rcases ht with ((((((h | h) | h) | h) | h) | h) | h) | h
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : b = 28 - a ∧ c = 0 ∧ x = 0 ∧ y = 0 := by omega
      exact (paws29_rel a (Finset.mem_Icc.2 (by omega))).1
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : c = 28 - a ∧ b = 0 ∧ x = 0 ∧ y = 0 := by omega
      exact (paws29_rel a (Finset.mem_Icc.2 (by omega))).2.1
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : y = 28 - a ∧ b = 0 ∧ x = 0 ∧ c = 0 := by omega
      exact (paws29_rel a (Finset.mem_Icc.2 (by omega))).2.2.1
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : x = 28 - b ∧ a = 0 ∧ c = 0 ∧ y = 0 := by omega
      exact (paws29_rel b (Finset.mem_Icc.2 (by omega))).2.2.2.1
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : y = 28 - b ∧ a = 0 ∧ c = 0 ∧ x = 0 := by omega
      exact (paws29_rel b (Finset.mem_Icc.2 (by omega))).2.2.2.2.1
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : x = 28 - c ∧ a = 0 ∧ b = 0 ∧ y = 0 := by omega
      exact (paws29_rel c (Finset.mem_Icc.2 (by omega))).2.2.2.2.2.1
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : y = 28 - c ∧ a = 0 ∧ b = 0 ∧ x = 0 := by omega
      exact (paws29_rel c (Finset.mem_Icc.2 (by omega))).2.2.2.2.2.2.1
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : y = 28 - x ∧ a = 0 ∧ b = 0 ∧ c = 0 := by omega
      exact (paws29_rel x (Finset.mem_Icc.2 (by omega))).2.2.2.2.2.2.2

theorem bad_orbits : orbitCount ({e | IsDeficit 28 e} \ realDef 29 28) = 3 := by
  rw [orbitCount_eq_card (S := {e | IsDeficit 28 e} \ realDef 29 28) paws29 (fun c hc => paws29_mem c hc) ?_ paws29_inj]
  · decide +kernel
  · rintro e ⟨he, hn⟩
    obtain ⟨i, j, hij, h0⟩ := he.exists_zero
    obtain ⟨σ, r0, r1⟩ := exists_perm_pair' i j hij
    have hr : MatRel (pull e σ) e := ⟨σ, fun _ _ => rfl⟩
    rcases mem_or_paw (he.pull σ) (by simp only [pull, r0, r1, h0]) with h | ⟨c, hc, h⟩
    · exact absurd (realDef_rel (by norm_num) hr h) hn
    · exact ⟨c, hc, h.trans hr⟩

theorem deficitOrbits_28 : deficitOrbits 28 = 6747 := by
  have h := deficitOrbits_eq_stableValue 28
  norm_num [stableValue, bTerm] at h
  exact_mod_cast h

/-- The count for `d = 29` and edge sum `146`. -/
theorem tetraCount_29_146 : tetraCount 29 146 = 6744 := by
  have h := tetraCount_add (d := 29) (k := 28) (by norm_num)
  rw [bad_orbits, deficitOrbits_28] at h
  norm_num at h
  omega

end EastHendriksenParkTetrahedra
