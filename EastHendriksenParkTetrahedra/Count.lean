/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EastHendriksenParkTetrahedra.Threshold
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card

/-!
# From tetrahedra to orbits of integer labellings

`tetraCount d (6 d - k)` counts the orbits of those deficit labellings with sum
`k` whose complement in `d` consists of the edge lengths of a tetrahedron.
-/

@[expose] public section

namespace EastHendriksenParkTetrahedra

/-- Labellings of ordered pairs of vertices. -/
abbrev Mat : Type := Fin 4 → Fin 4 → ℕ

/-- Two labellings agree after relabelling the vertices. -/
def MatRel (e f : Mat) : Prop := ∃ σ : Equiv.Perm (Fin 4), ∀ i j, e i j = f (σ i) (σ j)

theorem MatRel.refl (e : Mat) : MatRel e e := ⟨1, fun _ _ => rfl⟩

theorem MatRel.symm {e f : Mat} : MatRel e f → MatRel f e := by
  rintro ⟨σ, h⟩
  exact ⟨σ.symm, fun i j => by rw [h]; simp⟩

theorem MatRel.trans {e f g : Mat} : MatRel e f → MatRel f g → MatRel e g := by
  rintro ⟨σ, h⟩ ⟨τ, h'⟩
  exact ⟨σ.trans τ, fun i j => by rw [h, h']; rfl⟩

/-- The number of orbits represented in `S` if finite, and zero if there are infinitely many. -/
noncomputable def orbitCount (S : Set Mat) : ℕ :=
  Nat.card (Quot fun e f : S => MatRel e.1 f.1)

theorem matRel_equiv (S : Set Mat) : Equivalence fun e f : S => MatRel e.1 f.1 :=
  ⟨fun _ => MatRel.refl _, MatRel.symm, MatRel.trans⟩

theorem card_quot_eq {A B : Type*} {r : A → A → Prop} {s : B → B → Prop}
    (hs : Equivalence s) (f : A → B) (hf : ∀ a b, r a b ↔ s (f a) (f b))
    (surj : ∀ b, ∃ a, s (f a) b) : Nat.card (Quot r) = Nat.card (Quot s) := by
  refine Nat.card_congr (Equiv.ofBijective (Quot.map f fun a b h => (hf a b).1 h) ⟨?_, ?_⟩)
  · rintro ⟨a⟩ ⟨b⟩ h
    exact Quot.sound ((hf a b).2 ((hs.quot_mk_eq_iff _ _).1 h))
  · rintro ⟨b⟩
    obtain ⟨a, ha⟩ := surj b
    exact ⟨Quot.mk _ a, Quot.sound ha⟩

theorem deficitOrbits_eq (k : ℕ) : deficitOrbits k = orbitCount {e | IsDeficit k e} := rfl

theorem finite_quot {S : Set Mat} (hS : S.Finite) :
    Finite (Quot fun e f : S => MatRel e.1 f.1) := by
  have : Finite S := hS
  infer_instance

/-- The map of orbits induced by an inclusion. -/
theorem orbitCount_mono {S T : Set Mat} (hT : T.Finite) (h : S ⊆ T) :
    orbitCount S ≤ orbitCount T ∧
      (orbitCount S = orbitCount T → ∀ e ∈ T, ∃ f ∈ S, MatRel f e) := by
  have := finite_quot hT
  let φ : (Quot fun e f : S => MatRel e.1 f.1) → Quot fun e f : T => MatRel e.1 f.1 :=
    Quot.map (fun e => ⟨e.1, h e.2⟩) fun _ _ h => h
  have hi : Function.Injective φ := by
    rintro ⟨a⟩ ⟨b⟩ hab
    exact Quot.sound (((matRel_equiv T).quot_mk_eq_iff _ _).1 hab)
  refine ⟨Nat.card_le_card_of_injective φ hi, fun hc e he => ?_⟩
  obtain ⟨⟨f⟩, hf⟩ := (hi.bijective_of_nat_card_le hc.ge).2 (Quot.mk _ ⟨e, he⟩)
  exact ⟨f.1, f.2, ((matRel_equiv T).quot_mk_eq_iff _ _).1 hf⟩

theorem orbitCount_eq_iff {S T : Set Mat} (hT : T.Finite) (h : S ⊆ T)
    (hS : ∀ e f, MatRel e f → e ∈ S → f ∈ S) : orbitCount S = orbitCount T ↔ S = T := by
  refine ⟨fun hc => h.antisymm fun e he => ?_, fun h => by rw [h]⟩
  obtain ⟨f, hf, hr⟩ := (orbitCount_mono hT h).2 hc e he
  exact hS f e hr hf

theorem orbitCount_add_diff {S T : Set Mat} (hT : T.Finite) (h : S ⊆ T)
    (hS : ∀ e f, MatRel e f → e ∈ S → f ∈ S) :
    orbitCount S + orbitCount (T \ S) = orbitCount T := by
  have := finite_quot hT
  have := finite_quot (hT.subset h)
  have := finite_quot (hT.subset (Set.sdiff_subset (t := S)))
  let φ : (Quot fun e f : S => MatRel e.1 f.1) → Quot fun e f : T => MatRel e.1 f.1 :=
    Quot.map (fun e => ⟨e.1, h e.2⟩) fun _ _ h => h
  let ψ : (Quot fun e f : ↥(T \ S) => MatRel e.1 f.1) → Quot fun e f : T => MatRel e.1 f.1 :=
    Quot.map (fun e => ⟨e.1, e.2.1⟩) fun _ _ h => h
  unfold orbitCount
  rw [← Nat.card_sum]
  refine Nat.card_congr (Equiv.ofBijective (Sum.elim φ ψ) ⟨?_, ?_⟩)
  · rintro (a | a) (b | b) hab <;> obtain ⟨a⟩ := a <;> obtain ⟨b⟩ := b
    · exact congrArg _ (Quot.sound (((matRel_equiv T).quot_mk_eq_iff _ _).1 hab))
    · exact absurd (hS _ _ (((matRel_equiv T).quot_mk_eq_iff _ _).1 hab) a.2) b.2.2
    · exact absurd (hS _ _ (((matRel_equiv T).quot_mk_eq_iff _ _).1 hab).symm b.2) a.2.2
    · exact congrArg _ (Quot.sound (((matRel_equiv T).quot_mk_eq_iff _ _).1 hab))
  · rintro ⟨b⟩
    by_cases hb : b.1 ∈ S
    · exact ⟨Sum.inl (Quot.mk _ ⟨b.1, hb⟩), rfl⟩
    · exact ⟨Sum.inr (Quot.mk _ ⟨b.1, b.2, hb⟩), rfl⟩

/-- Counting orbits by a list of representatives. -/
theorem orbitCount_eq_card {S : Set Mat} (C : Finset Mat) (h1 : ∀ c ∈ C, c ∈ S)
    (h2 : ∀ e ∈ S, ∃ c ∈ C, MatRel c e) (h3 : ∀ c ∈ C, ∀ c' ∈ C, MatRel c c' → c = c') :
    orbitCount S = C.card := by
  rw [show C.card = Nat.card {c // c ∈ C} by simp]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun c : {c // c ∈ C} => Quot.mk _ (⟨c.1, h1 _ c.2⟩ : S)) ⟨?_, ?_⟩)).symm
  · intro a b hab
    exact Subtype.ext (h3 _ a.2 _ b.2 (((matRel_equiv S).quot_mk_eq_iff _ _).1 hab))
  · rintro ⟨e⟩
    obtain ⟨c, hc, hr⟩ := h2 e.1 e.2
    exact ⟨⟨c, hc⟩, Quot.sound hr⟩

theorem IsDeficit.le {k : ℕ} {e : Mat} (h : IsDeficit k e) (i j : Fin 4) : e i j ≤ k := by
  have h1 := h.sum_eq
  have hs := h.symm
  have hd := h.diag
  have a := hs 1 0
  have b := hs 2 0
  have c := hs 3 0
  have d := hs 2 1
  have e' := hs 3 1
  have f := hs 3 2
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hd] <;> omega

theorem finite_deficit (k : ℕ) : {e : Mat | IsDeficit k e}.Finite := by
  refine (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Iic k).subset ?_
  intro e he i j
  exact he.le i j

/-- Strict face and positive Cayley-Menger value, in integers. -/
def Good (m : Mat) : Prop :=
  (m 0 1 < m 0 2 + m 1 2 ∧ m 0 2 < m 0 1 + m 1 2 ∧ m 1 2 < m 0 1 + m 0 2) ∧
    0 < cm ((m 0 1 : ℤ) ^ 2) ((m 2 3 : ℤ) ^ 2) ((m 0 2 : ℤ) ^ 2) ((m 1 3 : ℤ) ^ 2)
      ((m 0 3 : ℤ) ^ 2) ((m 1 2 : ℤ) ^ 2)

theorem cm_cast (a₁ a₂ b₁ b₂ c₁ c₂ : ℤ) :
    ((cm a₁ a₂ b₁ b₂ c₁ c₂ : ℤ) : ℝ) = cm (a₁ : ℝ) a₂ b₁ b₂ c₁ c₂ := by
  unfold cm; push_cast; ring

theorem realizable_nat {m : Mat} (hp : ∀ i j, i ≠ j → 0 < m i j) :
    Realizable (m 0 1) (m 2 3) (m 0 2) (m 1 3) (m 0 3) (m 1 2) ↔ Good m := by
  have q : ∀ i j, i ≠ j → (0 : ℝ) < m i j := fun i j h => by exact_mod_cast hp i j h
  rw [realizable_iff (q _ _ (by decide)) (q _ _ (by decide)) (q _ _ (by decide))
    (q _ _ (by decide)) (q _ _ (by decide)) (q _ _ (by decide))]
  unfold Good Tri
  rw [← Int.cast_pos (R := ℝ), cm_cast]
  push_cast
  norm_cast

/-- The complement of a labelling in `d`. -/
def compl (d : ℕ) (e : Mat) : Mat := fun i j => if i = j then 0 else d - e i j

theorem compl_rel {d : ℕ} {e f : Mat} (h : MatRel e f) : MatRel (compl d e) (compl d f) := by
  obtain ⟨σ, h⟩ := h
  exact ⟨σ, fun i j => by simp only [compl, h i j, σ.injective.eq_iff]⟩

theorem compl_ne {d : ℕ} {e : Mat} {i j : Fin 4} (h : i ≠ j) : compl d e i j = d - e i j := by
  simp [compl, h]

/-- Deficit labellings whose complement is realizable. -/
def realDef (d k : ℕ) : Set Mat :=
  {e | IsDeficit k e ∧ (∀ i j, e i j < d) ∧ Good (compl d e)}

/-- Distances of a labelled quadruple, rounded down. -/
noncomputable def natDist (p : Fin 4 → E3) : Mat := fun i j => ⌊dist (p i) (p j)⌋₊

theorem natDist_cast {d n : ℕ} {p : Fin 4 → E3} (h : IsIntegerTetrahedron d n p) (i j : Fin 4) :
    (natDist p i j : ℝ) = dist (p i) (p j) := by
  obtain ⟨m, hm⟩ := h.integral i j
  simp [natDist, hm]

theorem sameShape_iff {d n : ℕ} {p q : Fin 4 → E3} (hp : IsIntegerTetrahedron d n p)
    (hq : IsIntegerTetrahedron d n q) : SameShape p q ↔ MatRel (natDist p) (natDist q) := by
  refine exists_congr fun σ => ?_
  rw [congruent_iff_dist_eq]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← Nat.cast_inj (R := ℝ), natDist_cast hp, natDist_cast hq]
  rfl

theorem dist_pos_of_tet {d n : ℕ} {p : Fin 4 → E3} (h : IsIntegerTetrahedron d n p)
    {i j : Fin 4} (hij : i ≠ j) : 0 < dist (p i) (p j) :=
  dist_pos.2 (h.nondegenerate.injective.ne hij)

theorem compl_compl {d : ℕ} {e : Mat} (hd : ∀ i, e i i = 0) (h : ∀ i j, e i j ≤ d) :
    compl d (compl d e) = e := by
  funext i j
  by_cases hij : i = j
  · subst hij; simp [compl, hd]
  · rw [compl_ne hij, compl_ne hij]; have := h i j; omega

theorem compl_natDist_mem {d k : ℕ} (hk : k ≤ 6 * d) {p : Fin 4 → E3}
    (h : IsIntegerTetrahedron d (6 * d - k) p) : compl d (natDist p) ∈ realDef d k := by
  have hc := natDist_cast h
  have hle : ∀ i j, natDist p i j ≤ d := fun i j => by
    have := h.dist_le i j
    rw [← hc] at this
    exact_mod_cast this
  have hpos : ∀ i j, i ≠ j → 0 < natDist p i j := fun i j hij => by
    have := dist_pos_of_tet h hij
    rw [← hc] at this
    exact_mod_cast this
  have hd0 : ∀ i, natDist p i i = 0 := fun i => by simp [natDist]
  have hsym : ∀ i j, natDist p i j = natDist p j i := fun i j => by simp [natDist, dist_comm]
  have hsum : natDist p 0 1 + natDist p 0 2 + natDist p 0 3 + natDist p 1 2 + natDist p 1 3
      + natDist p 2 3 = 6 * d - k := by
    have := h.edgeSum_eq
    unfold edgeSum at this
    simp only [← hc] at this
    exact_mod_cast this
  have hdpos : 0 < d := (hpos 0 1 (by decide)).trans_le (hle 0 1)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j; simp only [compl, hsym i j, eq_comm]
  · intro i; simp [compl]
  · rw [compl_ne (by decide), compl_ne (by decide), compl_ne (by decide), compl_ne (by decide),
      compl_ne (by decide), compl_ne (by decide)]
    have := hle 0 1
    have := hle 0 2
    have := hle 0 3
    have := hle 1 2
    have := hle 1 3
    have := hle 2 3
    omega
  · obtain ⟨i, j, hij⟩ := h.attained
    have hne : i ≠ j := by
      rintro rfl
      rw [dist_self] at hij
      have : (d : ℝ) = 0 := hij.symm
      have : d = 0 := by exact_mod_cast this
      omega
    refine ⟨i, j, hne, ?_⟩
    rw [← hc] at hij
    have : natDist p i j = d := by exact_mod_cast hij
    rw [compl_ne hne]; omega
  · intro i j
    by_cases hij : i = j
    · subst hij; simpa [compl] using hdpos
    · rw [compl_ne hij]; have := hpos i j hij; omega
  · rw [compl_compl hd0 hle]
    exact (realizable_nat hpos).1 ⟨p, h.nondegenerate, by simp [hc]⟩

theorem exists_tet {d k : ℕ} {e : Mat} (h : e ∈ realDef d k) :
    ∃ p, IsIntegerTetrahedron d (6 * d - k) p ∧ compl d (natDist p) = e := by
  obtain ⟨he, hlt, hg⟩ := h
  have hpos : ∀ i j, i ≠ j → 0 < compl d e i j := fun i j hij => by
    rw [compl_ne hij]; have := hlt i j; omega
  obtain ⟨p, hp, a1, a2, a3, a4, a5, a6⟩ := (realizable_nat hpos).2 hg
  have hsym : ∀ i j, compl d e i j = compl d e j i := by
    intro i j; simp only [compl, he.symm i j, eq_comm]
  have hdist : ∀ i j, dist (p i) (p j) = compl d e i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp [compl]
    · exact a1
    · exact a3
    · exact a5
    · rw [dist_comm, hsym]; exact a1
    · simp [compl]
    · exact a6
    · exact a4
    · rw [dist_comm, hsym]; exact a3
    · rw [dist_comm, hsym]; exact a6
    · simp [compl]
    · exact a2
    · rw [dist_comm, hsym]; exact a5
    · rw [dist_comm, hsym]; exact a4
    · rw [dist_comm, hsym]; exact a2
    · simp [compl]
  have hle : ∀ i j, compl d e i j ≤ d := by
    intro i j; unfold compl; split_ifs <;> omega
  refine ⟨p, ⟨hp, fun i j => ⟨_, hdist i j⟩, fun i j => ?_, ?_, ?_⟩, ?_⟩
  · rw [hdist]; exact_mod_cast hle i j
  · obtain ⟨i, j, hij, h0⟩ := he.exists_zero
    exact ⟨i, j, by rw [hdist, compl_ne hij, h0]; simp⟩
  · unfold edgeSum
    simp only [hdist]
    norm_cast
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
  · have : natDist p = compl d e := by
      funext i j; simp [natDist, hdist]
    rw [this, compl_compl he.diag fun i j => (hlt i j).le]

/-- The count of integer tetrahedra as a number of orbits of deficit labellings. -/
theorem tetraCount_eq {d k : ℕ} (hk : k ≤ 6 * d) :
    tetraCount d (6 * d - k) = orbitCount (realDef d k) := by
  refine card_quot_eq (matRel_equiv _)
    (fun p => ⟨compl d (natDist p.1), compl_natDist_mem hk p.2⟩) ?_ ?_
  · intro p q
    rw [sameShape_iff p.2 q.2]
    refine ⟨compl_rel, fun h => ?_⟩
    have hle : ∀ p : {p : Fin 4 → E3 // IsIntegerTetrahedron d (6 * d - k) p},
        compl d (compl d (natDist p.1)) = natDist p.1 := fun p =>
      compl_compl (fun i => by simp [natDist]) fun i j => by
        have := p.2.dist_le i j
        rw [← natDist_cast p.2] at this
        exact_mod_cast this
    have := compl_rel (d := d) h
    rwa [hle, hle] at this
  · rintro ⟨e, he⟩
    obtain ⟨p, hp, h⟩ := exists_tet he
    exact ⟨⟨p, hp⟩, by simp only [h]; exact MatRel.refl _⟩

theorem realDef_subset (d k : ℕ) : realDef d k ⊆ {e | IsDeficit k e} := fun _ h => h.1

/-- Relabelling the vertices of a realizable labelling. -/
theorem realDef_rel {d k : ℕ} (hk : k ≤ 6 * d) {e f : Mat} (h : MatRel e f)
    (he : e ∈ realDef d k) : f ∈ realDef d k := by
  obtain ⟨p, hp, rfl⟩ := exists_tet he
  obtain ⟨σ, hσ⟩ := h.symm
  have hq : IsIntegerTetrahedron d (6 * d - k) (p ∘ σ) := by
    refine ⟨(affineIndependent_equiv σ).2 hp.nondegenerate, fun i j => hp.integral _ _,
      fun i j => hp.dist_le _ _, ?_, by rw [edgeSum_comp, hp.edgeSum_eq]⟩
    obtain ⟨i, j, hij⟩ := hp.attained
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩
  have := compl_natDist_mem hk hq
  convert this using 1
  funext i j
  rw [hσ]
  simp [compl, natDist]

/-- The count never exceeds the number of deficit orbits. -/
theorem tetraCount_le {d k : ℕ} (hk : k ≤ 6 * d) :
    tetraCount d (6 * d - k) ≤ deficitOrbits k := by
  rw [tetraCount_eq hk, deficitOrbits_eq]
  exact (orbitCount_mono (finite_deficit k) (realDef_subset d k)).1

/-- Equality holds exactly when every deficit labelling is realizable. -/
theorem tetraCount_eq_iff {d k : ℕ} (hk : k ≤ 6 * d) :
    tetraCount d (6 * d - k) = deficitOrbits k ↔ ∀ e, IsDeficit k e → e ∈ realDef d k := by
  rw [tetraCount_eq hk, deficitOrbits_eq, orbitCount_eq_iff (finite_deficit k)
    (realDef_subset d k) fun e f h he => realDef_rel hk h he]
  exact ⟨fun h e he => h ▸ he, fun h => (realDef_subset d k).antisymm h⟩

/-- The count plus the orbits of labellings that are not realizable. -/
theorem tetraCount_add {d k : ℕ} (hk : k ≤ 6 * d) :
    tetraCount d (6 * d - k) + orbitCount ({e | IsDeficit k e} \ realDef d k)
      = deficitOrbits k := by
  rw [tetraCount_eq hk, deficitOrbits_eq]
  exact orbitCount_add_diff (finite_deficit k) (realDef_subset d k)
    fun e f h he => realDef_rel hk h he

/-- Every deficit labelling below the threshold is realizable. -/
theorem mem_realDef_of_lt {d k : ℕ} (h : (k : ℝ) < (2 - alpha) * d) {e : Mat}
    (he : IsDeficit k e) : e ∈ realDef d k := by
  have ha := alpha_bounds.1
  norm_num at ha
  have hkd : k < d := by
    have : (k : ℝ) < d := by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    exact_mod_cast this
  have hlt : ∀ i j, e i j < d := fun i j => (he.le i j).trans_lt hkd
  have hpos : ∀ i j, i ≠ j → 0 < compl d e i j := fun i j hij => by
    rw [compl_ne hij]; have := hlt i j; omega
  have hpos' : ∀ i j, i ≠ j → (0 : ℝ) < compl d e i j := fun i j hij => by
    exact_mod_cast hpos i j hij
  have hle : ∀ i j, (compl d e i j : ℝ) ≤ d := by
    intro i j
    have : compl d e i j ≤ d := by unfold compl; split_ifs <;> omega
    exact_mod_cast this
  refine ⟨he, hlt, (realizable_nat hpos).1 ?_⟩
  refine realizable_of_sum (D := d) (hpos' _ _ (by decide)) (hpos' _ _ (by decide))
    (hpos' _ _ (by decide)) (hpos' _ _ (by decide)) (hpos' _ _ (by decide))
    (hpos' _ _ (by decide)) (hle _ _) (hle _ _) (hle _ _) (hle _ _) (hle _ _) (hle _ _) ?_
  have hsum : compl d e 0 1 + compl d e 2 3 + compl d e 0 2 + compl d e 1 3 + compl d e 0 3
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
  have : (compl d e 0 1 + compl d e 2 3 + compl d e 0 2 + compl d e 1 3 + compl d e 0 3
      + compl d e 1 2 + k : ℝ) = 6 * d := by exact_mod_cast hsum
  linarith

end EastHendriksenParkTetrahedra
