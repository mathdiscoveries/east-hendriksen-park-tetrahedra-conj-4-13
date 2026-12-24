/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EastHendriksenParkTetrahedra.Exact
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Fin

/-!
# The number of deficit orbits

Burnside's lemma for the action of the vertex permutations gives
`deficitOrbits k = stableValue k` in `ℚ` for every `k`. The value is `1` at zero
and follows the printed quasi-polynomial for positive `k`.
-/

@[expose] public section

namespace EastHendriksenParkTetrahedra

/-! ### Solutions of weighted linear equations -/

/-- Lists of natural numbers with prescribed weighted sum. -/
def Sols : List ℕ → ℕ → Set (List ℕ)
  | [], k => {l | l = [] ∧ k = 0}
  | w :: ws, k => {l | ∃ a t, l = a :: t ∧ w * a ≤ k ∧ t ∈ Sols ws (k - w * a)}

@[simp] theorem nil_mem_nil {k : ℕ} : [] ∈ Sols [] k ↔ k = 0 := by simp [Sols]

@[simp] theorem cons_mem_nil {a : ℕ} {t : List ℕ} {k : ℕ} : ¬a :: t ∈ Sols [] k := by
  simp [Sols]

@[simp] theorem nil_mem_cons {w : ℕ} {ws : List ℕ} {k : ℕ} : ¬[] ∈ Sols (w :: ws) k := by
  simp [Sols]

@[simp] theorem cons_mem_cons {w a : ℕ} {ws t : List ℕ} {k : ℕ} :
    a :: t ∈ Sols (w :: ws) k ↔ w * a ≤ k ∧ t ∈ Sols ws (k - w * a) := by
  simp [Sols]

/-- Raise the first entry of a list. -/
def bump : List ℕ → List ℕ
  | [] => []
  | a :: t => (a + 1) :: t

theorem bump_injective : Function.Injective bump := by
  rintro (_ | ⟨a, t⟩) (_ | ⟨b, s⟩) h <;> simp_all [bump]

theorem sols_lt {w : ℕ} {ws : List ℕ} {k : ℕ} (h : k < w) :
    Sols (w :: ws) k = List.cons 0 '' Sols ws k := by
  ext l
  rcases l with _ | ⟨a, t⟩
  · simp
  · simp only [cons_mem_cons, Set.mem_image, List.cons.injEq, exists_eq_right_right]
    constructor
    · rintro ⟨h1, h2⟩
      have : a = 0 := by
        by_contra hne
        have := Nat.le_mul_of_pos_right w (Nat.pos_of_ne_zero hne)
        omega
      subst this
      exact ⟨by simpa using h2, rfl⟩
    · rintro ⟨h1, rfl⟩
      exact ⟨by simp, by simpa using h1⟩

theorem sols_add {w : ℕ} {ws : List ℕ} {k : ℕ} :
    Sols (w :: ws) (k + w) = List.cons 0 '' Sols ws (k + w) ∪ bump '' Sols (w :: ws) k := by
  ext l
  rcases l with _ | ⟨a, t⟩
  · simp only [nil_mem_cons, Set.mem_union, Set.mem_image, false_iff]
    rintro (⟨x, _, h⟩ | ⟨x, h1, h⟩)
    · simp at h
    · rcases x with _ | ⟨b, s⟩
      · simp at h1
      · simp [bump] at h
  · simp only [cons_mem_cons, Set.mem_union, Set.mem_image, List.cons.injEq,
      exists_eq_right_right]
    constructor
    · rintro ⟨h1, h2⟩
      rcases a with _ | a
      · left; exact ⟨by simpa using h2, rfl⟩
      · right
        rw [Nat.mul_succ] at h1 h2
        refine ⟨a :: t, ?_, rfl⟩
        rw [cons_mem_cons]
        exact ⟨by omega, by rwa [show k + w - (w * a + w) = k - w * a by omega] at h2⟩
    · rintro (⟨h1, rfl⟩ | ⟨x, h1, h⟩)
      · exact ⟨by simp, by simpa using h1⟩
      · rcases x with _ | ⟨b, s⟩
        · simp at h1
        · simp only [bump, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [cons_mem_cons] at h1
          rw [Nat.mul_succ]
          exact ⟨by omega, by
            rw [show k + w - (w * b + w) = k - w * b by omega]; exact h1.2⟩

theorem sols_finite : ∀ (ws : List ℕ), (∀ w ∈ ws, 0 < w) → ∀ k, (Sols ws k).Finite
  | [], _, k => (Set.finite_singleton []).subset fun _ h => h.1
  | w :: ws, hw, k => by
    have ih := sols_finite ws fun v hv => hw v (List.mem_cons_of_mem _ hv)
    have hw0 : 0 < w := hw w List.mem_cons_self
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      rcases lt_or_ge k w with h | h
      · rw [sols_lt h]; exact (ih k).image _
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
        rw [sols_add]
        exact ((ih _).image _).union ((IH j (by omega)).image _)

/-- The number of solutions when finite, and zero otherwise. -/
noncomputable def cnt (ws : List ℕ) (k : ℕ) : ℕ := (Sols ws k).ncard

theorem cnt_nil_zero : cnt [] 0 = 1 := by
  have : Sols [] 0 = {[]} := by ext; simp [Sols]
  rw [cnt, this, Set.ncard_singleton]

theorem cnt_nil_succ (k : ℕ) : cnt [] (k + 1) = 0 := by
  have : Sols [] (k + 1) = ∅ := by ext; simp [Sols]
  rw [cnt, this, Set.ncard_empty]

theorem cnt_lt {w : ℕ} {ws : List ℕ} {k : ℕ} (h : k < w) : cnt (w :: ws) k = cnt ws k := by
  rw [cnt, sols_lt h, Set.ncard_image_of_injective _ (List.cons_injective), cnt]

theorem cnt_add {w : ℕ} {ws : List ℕ} (hw : ∀ v ∈ w :: ws, 0 < v) (k : ℕ) :
    cnt (w :: ws) (k + w) = cnt ws (k + w) + cnt (w :: ws) k := by
  rw [cnt, sols_add, Set.ncard_union_eq ?_
    ((sols_finite _ (fun v hv => hw v (List.mem_cons_of_mem _ hv)) _).image _)
    ((sols_finite _ hw _).image _), Set.ncard_image_of_injective _ (List.cons_injective),
    Set.ncard_image_of_injective _ bump_injective, cnt, cnt]
  rw [Set.disjoint_left]
  rintro _ ⟨x, _, rfl⟩ ⟨y, _, hy⟩
  rcases y with _ | ⟨b, s⟩ <;> simp [bump] at hy

theorem cnt_one1 (k : ℕ) : cnt [1] k = 1 := by
  induction k with
  | zero => rw [cnt_lt (by norm_num), cnt_nil_zero]
  | succ k ih => rw [cnt_add (by simp), cnt_nil_succ, ih]

theorem cnt_one2 (k : ℕ) : cnt [1, 1] k = k + 1 := by
  induction k with
  | zero => rw [cnt_lt (by norm_num), cnt_one1]
  | succ k ih => rw [cnt_add (by simp), cnt_one1, ih]; ring

theorem cnt_one3 (k : ℕ) : 2 * cnt [1, 1, 1] k = (k + 1) * (k + 2) := by
  induction k with
  | zero => rw [cnt_lt (by norm_num), cnt_one2]
  | succ k ih => rw [cnt_add (by simp), cnt_one2, mul_add, ih]; ring

theorem cnt_one4 (k : ℕ) : 6 * cnt [1, 1, 1, 1] k = (k + 1) * (k + 2) * (k + 3) := by
  induction k with
  | zero => rw [cnt_lt (by norm_num)]; have := cnt_one3 0; omega
  | succ k ih =>
    rw [cnt_add (by simp), mul_add, ih]; have := cnt_one3 (k + 1); linear_combination 3 * this

theorem cnt_one5 (k : ℕ) :
    24 * cnt [1, 1, 1, 1, 1] k = (k + 1) * (k + 2) * (k + 3) * (k + 4) := by
  induction k with
  | zero => rw [cnt_lt (by norm_num)]; have := cnt_one4 0; omega
  | succ k ih =>
    rw [cnt_add (by simp), mul_add, ih]; have := cnt_one4 (k + 1); linear_combination 4 * this

theorem cnt_one6 (k : ℕ) : 120 * cnt [1, 1, 1, 1, 1, 1] k
    = (k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5) := by
  induction k with
  | zero => rw [cnt_lt (by norm_num)]; have := cnt_one5 0; omega
  | succ k ih =>
    rw [cnt_add (by simp), mul_add, ih]; have := cnt_one5 (k + 1); linear_combination 5 * this

theorem cnt_two3 (j : ℕ) : cnt [2, 1, 1] (2 * j) = (j + 1) ^ 2 ∧
    cnt [2, 1, 1] (2 * j + 1) = (j + 1) * (j + 2) := by
  induction j with
  | zero => rw [cnt_lt (w := 2) (ws := [1, 1]) (by norm_num),
    cnt_lt (w := 2) (ws := [1, 1]) (by norm_num), cnt_one2, cnt_one2]; simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, show 2 * j + 2 + 1 = 2 * j + 1 + 2 by ring,
      cnt_add (w := 2) (ws := [1, 1]) (by simp),
        cnt_add (w := 2) (ws := [1, 1]) (by simp), ih.1, ih.2, cnt_one2, cnt_one2]
    constructor <;> ring

theorem cnt_two4 (j : ℕ) :
    6 * cnt [2, 2, 1, 1] (2 * j) = (j + 1) * (j + 2) * (2 * j + 3) ∧
    3 * cnt [2, 2, 1, 1] (2 * j + 1) = (j + 1) * (j + 2) * (j + 3) := by
  induction j with
  | zero =>
    rw [cnt_lt (w := 2) (ws := [2, 1, 1]) (by norm_num),
      cnt_lt (w := 2) (ws := [2, 1, 1]) (by norm_num), (cnt_two3 0).1, (cnt_two3 0).2]; simp
  | succ j ih =>
    have h := cnt_two3 (j + 1)
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, show 2 * j + 2 + 1 = 2 * j + 1 + 2 by ring] at h ⊢
    rw [cnt_add (w := 2) (ws := [2, 1, 1]) (by simp),
      cnt_add (w := 2) (ws := [2, 1, 1]) (by simp), h.1, h.2]
    constructor
    · linear_combination ih.1
    · linear_combination ih.2

theorem cnt_three1 (j : ℕ) : cnt [3] (3 * j) = 1 ∧ cnt [3] (3 * j + 1) = 0 ∧
    cnt [3] (3 * j + 2) = 0 := by
  induction j with
  | zero =>
    rw [cnt_lt (w := 3) (ws := []) (by norm_num), cnt_lt (w := 3) (ws := []) (by norm_num),
      cnt_lt (w := 3) (ws := []) (by norm_num)]
    exact ⟨cnt_nil_zero, cnt_nil_succ _, cnt_nil_succ _⟩
  | succ j ih =>
    rw [show 3 * (j + 1) = 3 * j + 3 by ring, show 3 * j + 3 + 1 = 3 * j + 1 + 3 by ring,
      show 3 * j + 3 + 2 = 3 * j + 2 + 3 by ring, cnt_add (w := 3) (ws := []) (by simp),
        cnt_add (w := 3) (ws := []) (by simp),
      cnt_add (w := 3) (ws := []) (by simp), ih.1, ih.2.1, ih.2.2]
    exact ⟨by rw [cnt_nil_succ], by rw [cnt_nil_succ], by rw [cnt_nil_succ]⟩

theorem cnt_three2 (j : ℕ) : cnt [3, 3] (3 * j) = j + 1 ∧ cnt [3, 3] (3 * j + 1) = 0 ∧
    cnt [3, 3] (3 * j + 2) = 0 := by
  induction j with
  | zero =>
    rw [cnt_lt (w := 3) (ws := [3]) (by norm_num), cnt_lt (w := 3) (ws := [3]) (by norm_num),
      cnt_lt (w := 3) (ws := [3]) (by norm_num)]
    exact cnt_three1 0
  | succ j ih =>
    have h := cnt_three1 (j + 1)
    rw [show 3 * (j + 1) = 3 * j + 3 by ring, show 3 * j + 3 + 1 = 3 * j + 1 + 3 by ring,
      show 3 * j + 3 + 2 = 3 * j + 2 + 3 by ring] at h ⊢
    rw [cnt_add (w := 3) (ws := [3]) (by simp), cnt_add (w := 3) (ws := [3]) (by simp),
      cnt_add (w := 3) (ws := [3]) (by simp), ih.1, ih.2.1, ih.2.2, h.1,
      h.2.1, h.2.2]
    omega

theorem cnt_two1 (j : ℕ) : cnt [2] (2 * j) = 1 ∧ cnt [2] (2 * j + 1) = 0 := by
  induction j with
  | zero =>
    rw [cnt_lt (w := 2) (ws := []) (by norm_num), cnt_lt (w := 2) (ws := []) (by norm_num)]
    exact ⟨cnt_nil_zero, cnt_nil_succ _⟩
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, show 2 * j + 2 + 1 = 2 * j + 1 + 2 by ring,
      cnt_add (w := 2) (ws := []) (by simp), cnt_add (w := 2) (ws := []) (by simp), ih.1, ih.2]
    exact ⟨by rw [cnt_nil_succ], by rw [cnt_nil_succ]⟩

theorem cnt_four2 (j : ℕ) : cnt [4, 2] (4 * j) = j + 1 ∧ cnt [4, 2] (4 * j + 1) = 0 ∧
    cnt [4, 2] (4 * j + 2) = j + 1 ∧ cnt [4, 2] (4 * j + 3) = 0 := by
  induction j with
  | zero =>
    rw [cnt_lt (w := 4) (ws := [2]) (by norm_num), cnt_lt (w := 4) (ws := [2]) (by norm_num),
      cnt_lt (w := 4) (ws := [2]) (by norm_num), cnt_lt (w := 4) (ws := [2]) (by norm_num)]
    exact ⟨(cnt_two1 0).1, (cnt_two1 0).2, (cnt_two1 1).1, (cnt_two1 1).2⟩
  | succ j ih =>
    have h := cnt_two1 (2 * j + 2)
    have h' := cnt_two1 (2 * j + 3)
    rw [show 2 * (2 * j + 2) + 1 = 4 * j + 1 + 4 by ring,
      show 2 * (2 * j + 2) = 4 * j + 4 by ring] at h
    rw [show 2 * (2 * j + 3) + 1 = 4 * j + 3 + 4 by ring,
      show 2 * (2 * j + 3) = 4 * j + 2 + 4 by ring] at h'
    rw [show 4 * (j + 1) = 4 * j + 4 by ring, show 4 * j + 4 + 1 = 4 * j + 1 + 4 by ring,
      show 4 * j + 4 + 2 = 4 * j + 2 + 4 by ring, show 4 * j + 4 + 3 = 4 * j + 3 + 4 by ring,
      cnt_add (w := 4) (ws := [2]) (by simp), cnt_add (w := 4) (ws := [2]) (by simp),
        cnt_add (w := 4) (ws := [2]) (by simp),
        cnt_add (w := 4) (ws := [2]) (by simp), ih.1, ih.2.1,
      ih.2.2.1, ih.2.2.2, h.1, h.2, h'.1, h'.2]
    omega

/-! ### Labellings fixed by a permutation -/

/-- A labelling with given six labels. -/
def mk6 (a b c x y z : ℕ) : Mat :=
  ![![0, a, b, c], ![a, 0, x, y], ![b, x, 0, z], ![c, y, z, 0]]

theorem eq_mk6 {e : Mat} (hs : ∀ i j, e i j = e j i) (hd : ∀ i, e i i = 0) :
    e = mk6 (e 0 1) (e 0 2) (e 0 3) (e 1 2) (e 1 3) (e 2 3) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    first
      | exact hd _
      | rfl
      | exact hs _ _

/-- Labellings with sum `k` fixed by `σ`. -/
def Fx (σ : Equiv.Perm (Fin 4)) (k : ℕ) : Set Mat :=
  {e | (∀ i j, e i j = e j i) ∧ (∀ i, e i i = 0) ∧
    e 0 1 + e 0 2 + e 0 3 + e 1 2 + e 1 3 + e 2 3 = k ∧ pull e σ = e}

/-- Deficit labellings with sum `k` fixed by `σ`. -/
def Zx (σ : Equiv.Perm (Fin 4)) (k : ℕ) : Set Mat := {e | IsDeficit k e ∧ pull e σ = e}

theorem zx_finite (σ : Equiv.Perm (Fin 4)) (k : ℕ) : (Zx σ k).Finite :=
  (finite_deficit k).subset fun _ h => h.1

/-- Raise all six labels by one. -/
def raise (e : Mat) : Mat := fun i j => if i = j then 0 else e i j + 1

theorem fx_eq_zx {σ : Equiv.Perm (Fin 4)} {k : ℕ} (hk : k < 6) : Fx σ k = Zx σ k := by
  ext e
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1, h2, h3, ?_⟩, h4⟩
    by_contra hn
    push Not at hn
    have := hn 0 1 (by decide)
    have := hn 0 2 (by decide)
    have := hn 0 3 (by decide)
    have := hn 1 2 (by decide)
    have := hn 1 3 (by decide)
    have := hn 2 3 (by decide)
    omega
  · rintro ⟨h, h4⟩
    exact ⟨h.symm, h.diag, h.sum_eq, h4⟩

theorem fx_add {σ : Equiv.Perm (Fin 4)} {k : ℕ} : Fx σ (k + 6) = Zx σ (k + 6) ∪ raise '' Fx σ k := by
  ext e
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases hz : ∃ i j, i ≠ j ∧ e i j = 0
    · exact Or.inl ⟨⟨h1, h2, h3, hz⟩, h4⟩
    · right
      push Not at hz
      refine ⟨fun i j => e i j - 1, ⟨fun i j => by simp only [h1 i j], fun i => by simp [h2], ?_, ?_⟩,
        ?_⟩
      · have := hz 0 1 (by decide)
        have := hz 0 2 (by decide)
        have := hz 0 3 (by decide)
        have := hz 1 2 (by decide)
        have := hz 1 3 (by decide)
        have := hz 2 3 (by decide)
        beta_reduce
        omega
      · funext i j
        have := congrFun (congrFun h4 i) j
        simp only [pull] at this ⊢
        rw [this]
      · funext i j
        unfold raise
        split_ifs with h
        · rw [h, h2]
        · have := hz i j h; beta_reduce; omega
  · rintro (⟨h, h4⟩ | ⟨f, ⟨h1, h2, h3, h4⟩, rfl⟩)
    · exact ⟨h.symm, h.diag, h.sum_eq, h4⟩
    · refine ⟨fun i j => ?_, fun i => ?_, ?_, ?_⟩
      · simp only [raise, h1 i j, eq_comm]
      · simp [raise]
      · simp [raise]; omega
      · funext i j
        have := congrFun (congrFun h4 i) j
        simp only [pull] at this
        simp only [pull, raise, σ.injective.eq_iff, this]

theorem raise_inj {σ : Equiv.Perm (Fin 4)} {k : ℕ} : Set.InjOn raise (Fx σ k) := by
  intro e he f hf h
  funext i j
  by_cases hij : i = j
  · rw [hij, he.2.1, hf.2.1]
  · have := congrFun (congrFun h i) j
    simpa [raise, hij] using this

theorem fx_finite (σ : Equiv.Perm (Fin 4)) (k : ℕ) : (Fx σ k).Finite := by
  refine (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Iic k).subset ?_
  intro e he i j
  obtain ⟨h1, h2, h3, h4⟩ := he
  rw [Set.mem_Iic, eq_mk6 h1 h2]
  fin_cases i <;> fin_cases j <;> simp [mk6] <;> omega

theorem ncard_fx_add (σ : Equiv.Perm (Fin 4)) (k : ℕ) :
    (Fx σ (k + 6)).ncard = (Zx σ (k + 6)).ncard + (Fx σ k).ncard := by
  rw [fx_add, Set.ncard_union_eq _ (zx_finite _ _) ((fx_finite _ _).image _),
    raise_inj.ncard_image]
  rw [Set.disjoint_left]
  rintro _ ⟨h, _⟩ ⟨f, _, rfl⟩
  obtain ⟨i, j, hij, h0⟩ := h.exists_zero
  simp [raise, hij] at h0

/-- Representatives of the five conjugacy classes. -/
def rep : Fin 5 → Equiv.Perm (Fin 4) :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3]

theorem fx_rep0 (k : ℕ) : (Fx (rep 0) k).ncard = cnt [1, 1, 1, 1, 1, 1] k := by
  refine Set.ncard_congr (fun e _ => [e 0 1, e 0 2, e 0 3, e 1 2, e 1 3, e 2 3]) ?_ ?_ ?_
  · rintro e ⟨h1, h2, h3, h4⟩
    simp only [cons_mem_cons, nil_mem_nil]
    omega
  · rintro e f he hf h
    simp only [List.cons.injEq] at h
    rw [eq_mk6 he.1 he.2.1, eq_mk6 hf.1 hf.2.1]
    simp only [h]
  · rintro (_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, t⟩⟩⟩⟩⟩⟩⟩) h <;>
      simp only [cons_mem_cons, nil_mem_cons, cons_mem_nil, nil_mem_nil, and_false] at h
    refine ⟨mk6 a b c x y z, ⟨?_, ?_, ?_, rfl⟩, rfl⟩
    · intro i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i; fin_cases i <;> rfl
    · simp [mk6]; omega

theorem fx_rep1 (k : ℕ) : (Fx (rep 1) k).ncard = cnt [2, 2, 1, 1] k := by
  have r0 : rep 1 0 = 1 := by decide
  have r1 : rep 1 1 = 0 := by decide
  have r2 : rep 1 2 = 2 := by decide
  have r3 : rep 1 3 = 3 := by decide
  have key : ∀ e ∈ Fx (rep 1) k, e 1 2 = e 0 2 ∧ e 1 3 = e 0 3 := by
    rintro e ⟨h1, h2, h3, h4⟩
    have a := congrFun (congrFun h4 0) 2
    have b := congrFun (congrFun h4 0) 3
    simp only [pull, r0, r2, r3] at a b
    exact ⟨a, b⟩
  refine Set.ncard_congr (fun e _ => [e 0 2, e 0 3, e 0 1, e 2 3]) ?_ ?_ ?_
  · intro e he
    obtain ⟨a, b⟩ := key e he
    obtain ⟨h1, h2, h3, h4⟩ := he
    simp only [cons_mem_cons, nil_mem_nil]
    omega
  · rintro e f he hf h
    simp only [List.cons.injEq] at h
    rw [eq_mk6 he.1 he.2.1, eq_mk6 hf.1 hf.2.1]
    simp only [key e he, key f hf, h]
  · rintro (_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨x, _ | ⟨w, t⟩⟩⟩⟩⟩) h <;>
      simp only [cons_mem_cons, nil_mem_cons, cons_mem_nil, nil_mem_nil, and_false] at h
    refine ⟨mk6 c a b a b x, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
    · intro i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i; fin_cases i <;> rfl
    · simp [mk6]; omega
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [pull, r0, r1, r2, r3, mk6]

theorem fx_rep2 (k : ℕ) : (Fx (rep 2) k).ncard = cnt [2, 2, 1, 1] k := by
  have r0 : rep 2 0 = 1 := by decide
  have r1 : rep 2 1 = 0 := by decide
  have r2 : rep 2 2 = 3 := by decide
  have r3 : rep 2 3 = 2 := by decide
  have key : ∀ e ∈ Fx (rep 2) k, e 1 3 = e 0 2 ∧ e 1 2 = e 0 3 := by
    rintro e ⟨h1, h2, h3, h4⟩
    have a := congrFun (congrFun h4 0) 2
    have b := congrFun (congrFun h4 0) 3
    simp only [pull, r0, r2, r3] at a b
    exact ⟨a, b⟩
  refine Set.ncard_congr (fun e _ => [e 0 2, e 0 3, e 0 1, e 2 3]) ?_ ?_ ?_
  · intro e he
    obtain ⟨a, b⟩ := key e he
    obtain ⟨h1, h2, h3, h4⟩ := he
    simp only [cons_mem_cons, nil_mem_nil]
    omega
  · rintro e f he hf h
    simp only [List.cons.injEq] at h
    rw [eq_mk6 he.1 he.2.1, eq_mk6 hf.1 hf.2.1]
    simp only [key e he, key f hf, h]
  · rintro (_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨x, _ | ⟨w, t⟩⟩⟩⟩⟩) h <;>
      simp only [cons_mem_cons, nil_mem_cons, cons_mem_nil, nil_mem_nil, and_false] at h
    refine ⟨mk6 c a b b a x, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
    · intro i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i; fin_cases i <;> rfl
    · simp [mk6]; omega
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [pull, r0, r1, r2, r3, mk6]

theorem fx_rep3 (k : ℕ) : (Fx (rep 3) k).ncard = cnt [3, 3] k := by
  have r0 : rep 3 0 = 1 := by decide
  have r1 : rep 3 1 = 2 := by decide
  have r2 : rep 3 2 = 0 := by decide
  have r3 : rep 3 3 = 3 := by decide
  have key : ∀ e ∈ Fx (rep 3) k, (e 1 2 = e 0 1 ∧ e 0 2 = e 0 1) ∧ e 1 3 = e 0 3 ∧
      e 2 3 = e 0 3 := by
    rintro e ⟨h1, h2, h3, h4⟩
    have a := congrFun (congrFun h4 0) 1
    have b := congrFun (congrFun h4 1) 2
    have c := congrFun (congrFun h4 0) 3
    have d := congrFun (congrFun h4 1) 3
    simp only [pull, r0, r1, r2, r3] at a b c d
    rw [h1 2 0] at b
    exact ⟨⟨a, by omega⟩, c, by omega⟩
  refine Set.ncard_congr (fun e _ => [e 0 1, e 0 3]) ?_ ?_ ?_
  · intro e he
    obtain ⟨⟨a, b⟩, c, d⟩ := key e he
    obtain ⟨h1, h2, h3, h4⟩ := he
    simp only [cons_mem_cons, nil_mem_nil]
    omega
  · rintro e f he hf h
    simp only [List.cons.injEq] at h
    rw [eq_mk6 he.1 he.2.1, eq_mk6 hf.1 hf.2.1]
    simp only [key e he, key f hf, h]
  · rintro (_ | ⟨a, _ | ⟨b, _ | ⟨w, t⟩⟩⟩) h <;>
      simp only [cons_mem_cons, nil_mem_cons, cons_mem_nil, nil_mem_nil, and_false] at h
    refine ⟨mk6 a a b a b b, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
    · intro i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i; fin_cases i <;> rfl
    · simp [mk6]; omega
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [pull, r0, r1, r2, r3, mk6]

theorem fx_rep4 (k : ℕ) : (Fx (rep 4) k).ncard = cnt [4, 2] k := by
  have r0 : rep 4 0 = 1 := by decide
  have r1 : rep 4 1 = 2 := by decide
  have r2 : rep 4 2 = 3 := by decide
  have r3 : rep 4 3 = 0 := by decide
  have key : ∀ e ∈ Fx (rep 4) k, (e 1 2 = e 0 1 ∧ e 2 3 = e 0 1) ∧ e 0 3 = e 0 1 ∧
      e 1 3 = e 0 2 := by
    rintro e ⟨h1, h2, h3, h4⟩
    have a := congrFun (congrFun h4 0) 1
    have b := congrFun (congrFun h4 1) 2
    have c := congrFun (congrFun h4 2) 3
    have d := congrFun (congrFun h4 0) 2
    simp only [pull, r0, r1, r2, r3] at a b c d
    rw [h1 3 0] at c
    exact ⟨⟨a, by omega⟩, by omega, d⟩
  refine Set.ncard_congr (fun e _ => [e 0 1, e 0 2]) ?_ ?_ ?_
  · intro e he
    obtain ⟨⟨a, b⟩, c, d⟩ := key e he
    obtain ⟨h1, h2, h3, h4⟩ := he
    simp only [cons_mem_cons, nil_mem_nil]
    omega
  · rintro e f he hf h
    simp only [List.cons.injEq] at h
    rw [eq_mk6 he.1 he.2.1, eq_mk6 hf.1 hf.2.1]
    simp only [key e he, key f hf, h]
  · rintro (_ | ⟨a, _ | ⟨b, _ | ⟨w, t⟩⟩⟩) h <;>
      simp only [cons_mem_cons, nil_mem_cons, cons_mem_nil, nil_mem_nil, and_false] at h
    refine ⟨mk6 a b a a b a, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
    · intro i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i; fin_cases i <;> rfl
    · simp [mk6]; omega
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [pull, r0, r1, r2, r3, mk6]

/-! ### The five fixed-point counts -/

theorem zx_rep0 {k : ℕ} (hk : 1 ≤ k) :
    4 * (Zx (rep 0) k).ncard = k ^ 4 + 15 * k ^ 2 + 8 := by
  rcases lt_or_ge k 6 with h | h
  · have h1 := cnt_one6 k
    rw [← fx_rep0, fx_eq_zx h] at h1
    interval_cases k <;> omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    have h0 := ncard_fx_add (rep 0) j
    have h1 := cnt_one6 j
    have h2 := cnt_one6 (j + 6)
    rw [← fx_rep0] at h1 h2
    zify at *
    refine mul_left_cancel₀ (show (30 : ℤ) ≠ 0 by norm_num) ?_
    linear_combination (-120) * h0 + h2 - h1

theorem zx_rep_two {i : Fin 5} (hi : ∀ k, (Fx (rep i) k).ncard = cnt [2, 2, 1, 1] k) {k : ℕ}
    (hk : 1 ≤ k) : 4 * (Zx (rep i) k).ncard + 3 * (k % 2) = 3 * k ^ 2 + 8 := by
  rcases lt_or_ge k 6 with h | h
  · have h1 := cnt_two4 (k / 2)
    rw [← hi, ← hi, fx_eq_zx (by omega), fx_eq_zx (by omega)] at h1
    interval_cases k <;> norm_num at h1 ⊢ <;> omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    have h0 := ncard_fx_add (rep i) j
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · have h1 := (cnt_two4 m).1
      have h2 := (cnt_two4 (m + 3)).1
      rw [← hi] at h1 h2
      rw [show 2 * (m + 3) = 2 * m + 6 by ring] at h2
      rw [show (2 * m + 6) % 2 = 0 by omega]
      zify at *
      refine mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num) ?_
      linear_combination (-12) * h0 + 2 * h2 - 2 * h1
    · have h1 := (cnt_two4 m).2
      have h2 := (cnt_two4 (m + 3)).2
      rw [← hi] at h1 h2
      rw [show 2 * (m + 3) + 1 = 2 * m + 1 + 6 by ring] at h2
      rw [show (2 * m + 1 + 6) % 2 = 1 by omega]
      zify at *
      refine mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num) ?_
      linear_combination (-12) * h0 + 4 * h2 - 4 * h1

theorem cnt_three2' (k : ℕ) : cnt [3, 3] k = if k % 3 = 0 then k / 3 + 1 else 0 := by
  obtain ⟨a, b, c⟩ := cnt_three2 (k / 3)
  have h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases h with h | h | h
  · rw [ite_eq_left h, ← a]; congr 1; omega
  · rw [ite_eq_right (by omega), ← b]; congr 1; omega
  · rw [ite_eq_right (by omega), ← c]; congr 1; omega

theorem cnt_four2' (k : ℕ) : cnt [4, 2] k = if k % 2 = 0 then k / 4 + 1 else 0 := by
  obtain ⟨a, b, c, d⟩ := cnt_four2 (k / 4)
  have h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases h with h | h | h | h
  · rw [ite_eq_left (by omega), ← a]; congr 1; omega
  · rw [ite_eq_right (by omega), ← b]; congr 1; omega
  · rw [ite_eq_left (by omega), ← c]; congr 1; omega
  · rw [ite_eq_right (by omega), ← d]; congr 1; omega

theorem zx_rep3 {k : ℕ} (hk : 1 ≤ k) :
    (Zx (rep 3) k).ncard = if k % 3 = 0 then 2 else 0 := by
  rcases lt_or_ge k 6 with h | h
  · rw [← fx_eq_zx h, fx_rep3, cnt_three2']
    split_ifs <;> omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    have h0 := ncard_fx_add (rep 3) j
    rw [fx_rep3, fx_rep3, cnt_three2', cnt_three2'] at h0
    split_ifs at h0 ⊢ <;> omega

theorem zx_rep4 {k : ℕ} (hk : 1 ≤ k) :
    (Zx (rep 4) k).ncard = if k % 4 = 0 then 2 else if k % 4 = 2 then 1 else 0 := by
  rcases lt_or_ge k 6 with h | h
  · rw [← fx_eq_zx h, fx_rep4, cnt_four2']
    split_ifs <;> omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    have h0 := ncard_fx_add (rep 4) j
    rw [fx_rep4, fx_rep4, cnt_four2', cnt_four2'] at h0
    split_ifs at h0 ⊢ <;> omega

/-! ### Burnside's lemma -/

/-- The conjugacy class of a permutation. -/
def cls (σ : Equiv.Perm (Fin 4)) : Fin 5 :=
  let c := (Finset.univ.filter fun i => σ i = i).card
  if c = 4 then 0 else if c = 2 then 1 else if c = 1 then 3
  else if σ (σ 0) = 0 then 2 else 4

theorem exists_conj : ∀ σ : Equiv.Perm (Fin 4), ∃ τ : Equiv.Perm (Fin 4),
    ∀ i, σ (τ i) = τ (rep (cls σ) i) := by decide +kernel

theorem cls_card : (Finset.univ.filter fun σ => cls σ = 0).card = 1 ∧
    (Finset.univ.filter fun σ => cls σ = 1).card = 6 ∧
    (Finset.univ.filter fun σ => cls σ = 2).card = 3 ∧
    (Finset.univ.filter fun σ => cls σ = 3).card = 8 ∧
    (Finset.univ.filter fun σ => cls σ = 4).card = 6 := by decide +kernel

theorem zx_conj {σ τ ρ : Equiv.Perm (Fin 4)} (h : ∀ i, σ (τ i) = τ (ρ i)) (k : ℕ) :
    (Zx σ k).ncard = (Zx ρ k).ncard := by
  refine Set.ncard_congr (fun e _ => pull e τ) ?_ ?_ ?_
  · rintro e ⟨h1, h2⟩
    refine ⟨h1.pull τ, ?_⟩
    funext i j
    have := congrFun (congrFun h2 (τ i)) (τ j)
    simp only [pull] at this ⊢
    rw [← h, ← h, this]
  · intro e f _ _ hef
    funext i j
    have := congrFun (congrFun hef (τ.symm i)) (τ.symm j)
    simpa [pull] using this
  · rintro f ⟨h1, h2⟩
    refine ⟨pull f τ.symm, ⟨h1.pull _, ?_⟩, ?_⟩
    · funext i j
      have := congrFun (congrFun h2 (τ.symm i)) (τ.symm j)
      simp only [pull] at this ⊢
      rw [← this]
      have e1 : ∀ i, τ.symm (σ i) = ρ (τ.symm i) := fun i => by
        rw [Equiv.symm_apply_eq, ← h, Equiv.apply_symm_apply]
      rw [e1, e1]
    · funext i j; simp [pull]

theorem burnside (k : ℕ) :
    ∑ σ : Equiv.Perm (Fin 4), (Zx σ k).ncard = deficitOrbits k * 24 := by
  classical
  let act : MulAction (Equiv.Perm (Fin 4)) {e : Mat // IsDeficit k e} :=
    { smul := fun σ e => ⟨pull e.1 σ⁻¹, e.2.pull _⟩
      one_smul := fun _ => rfl
      mul_smul := fun σ τ e => Subtype.ext (by
        funext i j
        change e.1 ((σ * τ)⁻¹ i) ((σ * τ)⁻¹ j) = e.1 (τ⁻¹ (σ⁻¹ i)) (τ⁻¹ (σ⁻¹ j))
        rw [mul_inv_rev]; rfl) }
  have hsm : ∀ (σ : Equiv.Perm (Fin 4)) (e : {e : Mat // IsDeficit k e}),
      (σ • e).1 = pull e.1 σ⁻¹ := fun _ _ => rfl
  have : Finite {e : Mat // IsDeficit k e} := finite_deficit k
  let ft : Fintype {e : Mat // IsDeficit k e} := Fintype.ofFinite _
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin 4))
    {e : Mat // IsDeficit k e}
  rw [show Fintype.card (Equiv.Perm (Fin 4)) = 24 by decide] at hB
  rw [show deficitOrbits k = Fintype.card
    (Quotient (MulAction.orbitRel (Equiv.Perm (Fin 4)) {e : Mat // IsDeficit k e})) from ?_, ← hB]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr ⟨fun e => ⟨⟨e.1, e.2.1⟩, ?_⟩, fun e => ⟨e.1.1, e.1.2, ?_⟩,
      fun _ => rfl, fun _ => rfl⟩
    · rw [MulAction.mem_fixedBy]
      apply Subtype.ext
      rw [hsm]
      funext i j
      have := congrFun (congrFun e.2.2 (σ⁻¹ i)) (σ⁻¹ j)
      simpa [pull] using this.symm
    · have h := congrArg Subtype.val (MulAction.mem_fixedBy.1 e.2)
      rw [hsm] at h
      funext i j
      have := congrFun (congrFun h (σ i)) (σ j)
      simpa [pull] using this.symm
  · rw [← Nat.card_eq_fintype_card]
    unfold deficitOrbits
    refine Nat.card_congr (Quot.congrRight fun e f => ?_)
    change _ ↔ e ∈ MulAction.orbit _ f
    rw [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨σ, h⟩
      refine ⟨σ⁻¹, Subtype.ext ?_⟩
      rw [hsm, inv_inv]
      funext i j
      exact (h i j).symm
    · rintro ⟨σ, h⟩
      refine ⟨σ⁻¹, fun i j => ?_⟩
      rw [← h, hsm]; rfl

theorem burnside' (k : ℕ) : deficitOrbits k * 24 = (Zx (rep 0) k).ncard
    + 6 * (Zx (rep 1) k).ncard + 3 * (Zx (rep 2) k).ncard + 8 * (Zx (rep 3) k).ncard
    + 6 * (Zx (rep 4) k).ncard := by
  have h1 : ∀ σ : Equiv.Perm (Fin 4), (Zx σ k).ncard = (Zx (rep (cls σ)) k).ncard := fun σ => by
    obtain ⟨τ, h⟩ := exists_conj σ
    exact zx_conj h k
  have h2 : ∀ i : Fin 5, ∑ σ ∈ Finset.univ.filter (fun σ => cls σ = i), (Zx σ k).ncard
      = (Finset.univ.filter fun σ => cls σ = i).card * (Zx (rep i) k).ncard := fun i => by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [h1, (Finset.mem_filter.1 hσ).2]
  rw [← burnside, ← Finset.sum_fiberwise Finset.univ cls, Fin.sum_univ_five, h2, h2, h2, h2, h2]
  obtain ⟨a, b, c, d, e⟩ := cls_card
  rw [a, b, c, d, e, one_mul]

/-- The number of deficit orbits equals the printed stable value, which is `1` at zero and
quasi-polynomial for positive `k`. -/
theorem deficitOrbits_eq_stableValue (k : ℕ) : (deficitOrbits k : ℚ) = stableValue k := by
  have hB := burnside' k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [← fx_eq_zx (by norm_num), ← fx_eq_zx (by norm_num), ← fx_eq_zx (by norm_num),
      ← fx_eq_zx (by norm_num), ← fx_eq_zx (by norm_num), fx_rep0, fx_rep1, fx_rep2, fx_rep3,
      fx_rep4, cnt_three2', cnt_four2'] at hB
    have h1 := cnt_one6 0
    have h2 := (cnt_two4 0).1
    have : deficitOrbits 0 = 1 := by norm_num at *; omega
    rw [this]
    norm_num [stableValue, bTerm]
  · have a0 := zx_rep0 hk
    have a1 := zx_rep_two fx_rep1 hk
    have a2 := zx_rep_two fx_rep2 hk
    rw [zx_rep3 hk, zx_rep4 hk] at hB
    have key : ∀ b : ℕ, bTerm k = b →
        27 * (k % 2) + b = 80 + 32 * (if k % 3 = 0 then 2 else 0)
          + 24 * (if k % 4 = 0 then 2 else if k % 4 = 2 then 1 else 0) →
        (deficitOrbits k : ℚ) = stableValue k := by
      intro b hb h
      have h5 : 96 * deficitOrbits k = k ^ 4 + 42 * k ^ 2 + b := by
        have e1 : 96 * deficitOrbits k + 27 * (k % 2) = k ^ 4 + 42 * k ^ 2 + 80
          + 32 * (if k % 3 = 0 then 2 else 0)
          + 24 * (if k % 4 = 0 then 2 else if k % 4 = 2 then 1 else 0) := by
          linarith
        omega
      rw [stableValue, hb, eq_div_iff (by norm_num)]
      have h6 : (96 * deficitOrbits k : ℚ) = k ^ 4 + 42 * k ^ 2 + b := by exact_mod_cast h5
      linarith
    have hne : k ≠ 0 := by omega
    have hr : k % 12 < 12 := Nat.mod_lt _ (by norm_num)
    have m2 : k % 2 = k % 12 % 2 := by omega
    have m3 : k % 3 = k % 12 % 3 := by omega
    have m4 : k % 4 = k % 12 % 4 := by omega
    rw [m2, m3, m4] at key
    unfold bTerm at key
    generalize k % 12 = r at *
    clear m2 m3 m4 hB a0 a1 a2
    interval_cases r
    · exact key 192 (by simp [hne]) (by norm_num)
    · exact key 53 (by simp [hne]) (by norm_num)
    · exact key 104 (by simp [hne]) (by norm_num)
    · exact key 117 (by simp [hne]) (by norm_num)
    · exact key 128 (by simp [hne]) (by norm_num)
    · exact key 53 (by simp [hne]) (by norm_num)
    · exact key 168 (by simp [hne]) (by norm_num)
    · exact key 53 (by simp [hne]) (by norm_num)
    · exact key 128 (by simp [hne]) (by norm_num)
    · exact key 117 (by simp [hne]) (by norm_num)
    · exact key 104 (by simp [hne]) (by norm_num)
    · exact key 53 (by simp [hne]) (by norm_num)

end EastHendriksenParkTetrahedra
