/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EastHendriksenParkTetrahedra.Legs
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.IntervalCases

/-!
# The least exceptional longest edge

`d* = 12386952821778676874628937202524952006243` is the smallest element of the exceptional
set. Membership is a comparison of explicit rationals. Below `d*` an exceptional `d` would make
`⌊α d⌋ / d` agree with one of 31 listed convergents of `α`, and none of these qualifies.
-/

@[expose] public section

open Real

namespace EastHendriksenParkTetrahedra

/-- Lower numerator for `α`, over `10 ^ 100`. -/
def aLow : ℤ :=
  10352761804100830493955953504961933133962756052797220552560128292602278989952079876894718987769986620

/-- Upper numerator for `α`, over `10 ^ 100`. -/
def aUp : ℤ :=
  10352761804100830493955953504961933133962756052797220552560128292602278989952079876894718987769986622

theorem alpha_enclosure : (aLow : ℝ) < alpha * 10 ^ 100 ∧ alpha * 10 ^ 100 < (aUp : ℝ) := by
  have h1 : (24494897427831780981972840747058913919659474806566701284326925672509603774573150265398594331046402348 : ℝ) / 10 ^ 100 < √6 := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  have h2 : √6 < (24494897427831780981972840747058913919659474806566701284326925672509603774573150265398594331046402349 : ℝ) / 10 ^ 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : (14142135623730950488016887242096980785696718753769480731766797379907324784621070388503875343276415727 : ℝ) / 10 ^ 100 < √2 := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  have h4 : √2 < (14142135623730950488016887242096980785696718753769480731766797379907324784621070388503875343276415728 : ℝ) / 10 ^ 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold alpha aLow aUp
  push_cast
  constructor
  · linarith
  · linarith

theorem exceptional_gap {d : ℕ} (h : d ∈ exceptional) : ∃ q : ℤ, q % 2 = 1 ∧ 0 < q ∧
    0 ≤ alpha * d - q ∧ (d : ℝ) * (alpha * d - q) ≤ 7 / 100 ∧
    (alpha * d) ^ 2 - (q : ℝ) ^ 2 < 72 / 1000 ∧ 29 ≤ d := by
  obtain ⟨m, hm, h'⟩ := exceptional_iff.1 h
  obtain ⟨h29, hg, -⟩ := exceptional_facts hm h'
  obtain ⟨s1, s2⟩ := sqrt3_bounds
  obtain ⟨a1, -⟩ := alpha_bounds
  have s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd : (29 : ℝ) ≤ d := by exact_mod_cast h29
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have key : (alpha * d) ^ 2 - (2 * (m : ℝ) + 1) ^ 2 < (2 - √3) ^ 2 := by
    have e1 : (alpha * d) ^ 2 = 4 * (2 - √3) * (d : ℝ) ^ 2 := by
      rw [mul_pow, alpha_sq]; ring
    have e2 : 4 * (2 - √3) * ((m : ℝ) ^ 2 + (m + 1) ^ 2 + √3 * (m * (m + 1)))
        = (2 * (m : ℝ) + 1) ^ 2 + (2 - √3) ^ 2 := by
      linear_combination (-(4 * (m : ℝ) ^ 2 + 4 * m) - 1) * s3
    have e3 := mul_lt_mul_of_pos_left h' (by linarith : (0 : ℝ) < 4 * (2 - √3))
    rw [e1]; linarith
  have key2 : (2 - √3) ^ 2 < 718 / 10000 := by nlinarith
  refine ⟨2 * m + 1, by omega, by omega, by push_cast; exact hg, ?_, by push_cast; linarith, h29⟩
  push_cast
  have f1 : (alpha * d - (2 * m + 1)) * (1.03527 * d) ≤
      (alpha * d - (2 * m + 1)) * (alpha * d + (2 * m + 1)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hg
  nlinarith

theorem near_convergent {p c A B E q : ℤ} {d : ℕ} (hc : 0 < c) (hA : 0 < A)
    (h1 : aUp * c - p * 10 ^ 100 ≤ E) (h2 : p * 10 ^ 100 - aLow * c ≤ E)
    (h3 : 7 * c * 10 ^ 100 + 100 * A * B * E < 100 * A * 10 ^ 100)
    (hAd : A ≤ d) (hdB : d ≤ B) (e0 : 0 ≤ alpha * d - q)
    (e1 : (d : ℝ) * (alpha * d - q) ≤ 7 / 100) : q * c = p * d := by
  obtain ⟨u1, u2⟩ := alpha_enclosure
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have h1' : (aUp : ℝ) * c - p * 10 ^ 100 ≤ E := by exact_mod_cast h1
  have h2' : (p : ℝ) * 10 ^ 100 - aLow * c ≤ E := by exact_mod_cast h2
  have h3' : 7 * (c : ℝ) * 10 ^ 100 + 100 * A * B * E < 100 * A * 10 ^ 100 := by exact_mod_cast h3
  have hAd' : (A : ℝ) ≤ d := by exact_mod_cast hAd
  have hdB' : (d : ℝ) ≤ B := by exact_mod_cast hdB
  generalize (10 : ℝ) ^ 100 = S at *
  have v1 := mul_lt_mul_of_pos_right u1 hc'
  have v2 := mul_lt_mul_of_pos_right u2 hc'
  have hE : (0 : ℝ) ≤ E := by linarith
  have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
  set f : ℝ := (alpha * c - p) * S with hf
  have f1 : f ≤ E := by rw [hf]; linarith
  have f2 : -E ≤ f := by rw [hf]; linarith
  have w0 : (d : ℝ) * E ≤ B * E := mul_le_mul_of_nonneg_right hdB' hE
  have w1 : (d : ℝ) * f ≤ B * E := (mul_le_mul_of_nonneg_left f1 hd0).trans w0
  have w2 : -(B * E) ≤ (d : ℝ) * f := by
    have := mul_le_mul_of_nonneg_left f2 hd0
    linarith
  have hS : 0 < S := by
    by_contra hn
    push Not at hn
    have h4 : 0 ≤ (A : ℝ) * (B * E) :=
      mul_nonneg hA'.le (mul_nonneg (hd0.trans hdB') hE)
    have h5 : aLow * (1 : ℝ) < aUp := by linarith
    have h6 : alpha * S ≤ 0 := mul_nonpos_of_nonneg_of_nonpos alpha_pos.le hn
    have h7 : (0 : ℝ) < aLow := by unfold aLow; norm_num
    linarith
  have w3 : (A : ℝ) * (alpha * d - q) ≤ 7 / 100 :=
    (mul_le_mul_of_nonneg_right hAd' e0).trans e1
  have w4 : 0 ≤ (A : ℝ) * (alpha * d - q) := mul_nonneg hA'.le e0
  have hcS : 0 < (c : ℝ) * S := mul_pos hc' hS
  have w5 := mul_le_mul_of_nonneg_left w3 hcS.le
  have w6 := mul_nonneg hcS.le w4
  have hAS : 0 < (A : ℝ) * S := mul_pos hA' hS
  have x1 := mul_le_mul_of_nonneg_left w1 hA'.le
  have x2 := mul_le_mul_of_nonneg_left w2 hA'.le
  have hid : (A : ℝ) * S * ((q : ℝ) * c - p * d)
      = A * (d * f) - c * S * (A * (alpha * d - q)) := by rw [hf]; ring
  have b1 : (A : ℝ) * S * ((q : ℝ) * c - p * d) < A * S * 1 := by rw [hid]; linarith
  have b2 : (A : ℝ) * S * (-1) < A * S * ((q : ℝ) * c - p * d) := by rw [hid]; linarith
  have c1 : (q : ℝ) * c - p * d < 1 := lt_of_mul_lt_mul_left b1 hAS.le
  have c2 : (-1 : ℝ) < (q : ℝ) * c - p * d := lt_of_mul_lt_mul_left b2 hAS.le
  have c1' : q * c - p * d < 1 := by exact_mod_cast c1
  have c2' : -1 < q * c - p * d := by exact_mod_cast c2
  omega

/-- The numerical conditions on a convergent `p / c` used for `A ≤ d ≤ B`. -/
def okEntry (p c A B : ℤ) : Bool :=
  decide (0 < c) && decide (0 < A) &&
  decide (7 * c * 10 ^ 100 + 100 * A * B *
    max (aUp * c - p * 10 ^ 100) (p * 10 ^ 100 - aLow * c) < 100 * A * 10 ^ 100) &&
  decide (Int.gcd p c = 1) &&
  (decide (p % 2 = 0) || decide (aUp * c < p * 10 ^ 100) ||
    decide (72 * (10 ^ 100) ^ 2 ≤ 1000 * ((aLow * c) ^ 2 - (p * 10 ^ 100) ^ 2)) || decide (B < c))

theorem notMem_of_okEntry {p c A B : ℤ} (h : okEntry p c A B = true) {d : ℕ} (hAd : A ≤ d)
    (hdB : d ≤ B) : d ∉ exceptional := by
  intro hd
  obtain ⟨q, hq, hq0, e0, e1, e2, h29⟩ := exceptional_gap hd
  simp only [okEntry, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hc, hA⟩, h3⟩, hg⟩, h4⟩ := h
  have hqc := near_convergent hc hA (le_max_left _ _) (le_max_right _ _) h3 hAd hdB e0 e1
  have hcop : IsCoprime c p := (Int.isCoprime_iff_gcd_eq_one.2 hg).symm
  obtain ⟨g, hg'⟩ : c ∣ (d : ℤ) := hcop.dvd_of_dvd_mul_left ⟨q, by rw [← hqc]; ring⟩
  have hqg : q = p * g := by
    have : q * c = p * g * c := by rw [hqc, hg']; ring
    exact mul_right_cancel₀ hc.ne' this
  have hg1 : 1 ≤ g := by
    by_contra hn
    have : c * g ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le (by omega)
    omega
  have hg1' : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hdr : (d : ℝ) = c * g := by exact_mod_cast hg'
  have hqr : (q : ℝ) = p * g := by exact_mod_cast hqg
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  obtain ⟨u1, u2⟩ := alpha_enclosure
  have hS : (0 : ℝ) < 10 ^ 100 := by positivity
  rcases h4 with ((h4 | h4) | h4) | h4
  · rw [hqg, Int.mul_emod, h4] at hq
    simp at hq
  · have h4' : (aUp : ℝ) * c < p * 10 ^ 100 := by exact_mod_cast h4
    have v2 := mul_lt_mul_of_pos_right u2 hc'
    have v3 : (alpha * c - p) * 10 ^ 100 < 0 := by linarith
    have v4 : alpha * c - p < 0 := by
      by_contra hn
      push Not at hn
      exact absurd (mul_nonneg hn hS.le) (not_le.2 v3)
    have v5 : alpha * d - q = (alpha * c - p) * g := by rw [hdr, hqr]; ring
    rw [v5] at e0
    exact absurd e0 (not_le.2 (mul_neg_of_neg_of_pos v4 (by linarith)))
  · have h4' : 72 * ((10 : ℝ) ^ 100) ^ 2 ≤
        1000 * (((aLow : ℝ) * c) ^ 2 - ((p : ℝ) * 10 ^ 100) ^ 2) := by exact_mod_cast h4
    have v1 := mul_lt_mul_of_pos_right u1 hc'
    have v0 : (0 : ℝ) ≤ aLow * c := mul_nonneg (by unfold aLow; norm_num) hc'.le
    have v3 := pow_le_pow_left₀ v0 v1.le 2
    have v6 : 72 / 1000 ≤ (alpha * c) ^ 2 - (p : ℝ) ^ 2 := by
      have hS2 : (0 : ℝ) < (10 ^ 100) ^ 2 := by positivity
      refine le_of_mul_le_mul_right ?_ hS2
      have : ((alpha * c) ^ 2 - (p : ℝ) ^ 2) * (10 ^ 100) ^ 2
          = (alpha * 10 ^ 100 * c) ^ 2 - (p * 10 ^ 100) ^ 2 := by ring
      rw [this]; linarith
    have v7 : (alpha * d) ^ 2 - (q : ℝ) ^ 2 = ((alpha * c) ^ 2 - (p : ℝ) ^ 2) * g ^ 2 := by
      rw [hdr, hqr]; ring
    have v8 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := one_le_pow₀ hg1'
    have v9 := mul_le_mul_of_nonneg_left v8 (by linarith : 0 ≤ (alpha * c) ^ 2 - (p : ℝ) ^ 2)
    linarith
  · have : c * 1 ≤ c * g := mul_le_mul_of_nonneg_left hg1 hc.le
    omega

/-- A chain of convergents covering `a ≤ d < t`. -/
def chain : ℤ → List (ℤ × ℤ × ℤ) → ℤ → Bool
  | a, [], t => decide (t ≤ a)
  | a, (p, c, B) :: l, t => okEntry p c a B && chain (B + 1) l t

theorem notMem_of_chain : ∀ (l : List (ℤ × ℤ × ℤ)) (a t : ℤ), chain a l t = true →
    ∀ d : ℕ, a ≤ d → (d : ℤ) < t → d ∉ exceptional
  | [], a, t, h, d, h1, h2 => by
    simp only [chain, decide_eq_true_eq] at h; omega
  | (p, c, B) :: l, a, t, h, d, h1, h2 => by
    simp only [chain, Bool.and_eq_true] at h
    rcases le_or_gt (d : ℤ) B with h3 | h3
    · exact notMem_of_okEntry h.1 h1 h3
    · exact notMem_of_chain l (B + 1) t h.2 d (by omega) h2

/-- The convergents `p / c` of `α`, each with the last `d` it is used for. -/
def convergents : List (ℤ × ℤ × ℤ) :=
  [(88, 85,
      521),
    (675, 652,
      13106),
    (148705, 143638,
      133568),
    (579882, 560123,
      4332689),
    (19002339, 18354850,
      54704384),
    (82536763, 79724391,
      654275367),
    (6038238513, 5832490525,
      5975982644),
    (49029736632, 47359088869,
      127834974586),
    (888573497889, 858296090167,
      2389577584942),
    (9214612635941, 8900632324305,
      24573543020196),
    (172691767509631, 166807438225060,
      256607858668740),
    (2030391166504893, 1961207265196264,
      6920398623685330),
    (15692358598535513, 15157654445714781,
      89810579667529081),
    (878221310784485097, 848296645284172405,
      1853357288652105660),
    (11201244802151818865, 10819571640984626859,
      22785103127703397182),
    (39643467462923608576, 38292649066088280209,
      1546521019027726589440),
    (3629958028730352018146, 3506270208296002752737,
      67011798321183681111839),
    (742148021271773831472265, 716859940675735165673776,
      4011603104538431140907463),
    (16657503361658560478823964, 16089912698522977718761721,
      69501254285673355691939948),
    (99202872148679589041471519, 95822616250462131146896550,
      1736867698738112425897557073),
    (2000714946335250341308254344, 1932542237707765600656692721,
      16746138298633891234858914715),
    (169167944589158162709828375569, 163403686658905916875496812335,
      266823182132879015077548605004),
    (883654901181863210855915767343, 853545090578476206527667430274,
      9101534759749195889024879403535),
    (12202000671956926789272992367233, 11786227581439760974511847211501,
      155357270844146497369512825623190),
    (1238418484231333490029853811086365, 1196220397672806285954514743561184,
      2966992676210698805817449138575787),
    (6544183130841054600616474002546896, 6321195498044627545620361952078901,
      57157217681417554297082613648015766),
    (139904682716124813593005661675657546, 135137546254282791029936630480779289,
      450467972724438412154444032518448046),
    (1112693278598157454143428819402713472, 1074779174536217700693872681894155411,
      12567790461732211018239433439971980821),
    (31295316483464533529609012604951634762, 30228954433268378410458371723517130797,
      251253035964997780727572567803417794754),
    (624793636390692513138036823279629981768, 603504309490831350508473561788448460529,
      10303408052141739751544293809204820401667),
    (12823917204250928786094559383534890443625, 12386952821778676874628937202524952006243,
      12386952821778676874628937202524952006242)]

theorem chain_convergents : chain 29 convergents dStar = true := by
  decide +kernel

theorem dStar_mem : dStar ∈ exceptional := by
  obtain ⟨u1, u2⟩ := alpha_enclosure
  rw [exceptional_iff]
  refine ⟨6411958602125464393047279691767445221812, ?_, ?_⟩
  · rw [Nat.floor_eq_iff (mul_nonneg alpha_pos.le (Nat.cast_nonneg _))]
    unfold aLow at u1
    unfold aUp at u2
    unfold dStar
    push_cast at u1 u2 ⊢
    constructor <;> linarith
  · have h3 : (17320508075688772935274463415058723669428052538103806280558069794519330169088000370811461867572485756 : ℝ) / 10 ^ 100 < √3 := by
      apply Real.lt_sqrt_of_sq_lt; norm_num
    unfold dStar
    push_cast
    linarith

/-- `d*` is the smallest exceptional longest edge. -/
theorem isLeast_exceptional : IsLeast exceptional dStar := by
  refine ⟨dStar_mem, fun d hd => ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨q, -, -, -, -, -, h29⟩ := exceptional_gap hd
  exact notMem_of_chain _ _ _ chain_convergents d (by exact_mod_cast h29) (by exact_mod_cast hn) hd

end EastHendriksenParkTetrahedra
