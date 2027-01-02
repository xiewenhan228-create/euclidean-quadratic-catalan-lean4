module

public import EuclideanCatalan.Basic

@[expose] public section

/-!
# `EuclideanCatalan/UnitsEvenEqualOdd.lean`

Unconditional proofs of Theorems 1.2, 1.3, and 1.4 across the three norm-Euclidean
imaginary quadratic rings `ℤ[√-2]`, `ℤ[(1 + √-7)/2]`, and `ℤ[(1 + √-11)/2]`:
- `thm2_unit_and_mixed_trichotomy`: Unit-base classification for classical `α^m - β^n = 1` in `ℤ[√-2]`
  and unit-base exclusion for signed `ε α^m + δ β^n = 1` (`ε, δ ∈ {±1}`) in `ℤ[ω₇]` and `ℤ[ω₁₁]`;
- `thm3_even_even_and_pell_dichotomy`: Classical even-even impossibility vs plus-signed Pell infinitude;
- `thm4_no_equal_odd_signed_catalan`: Equal odd exponents `ε α^(2r+1) + δ β^(2r+1) ≠ 1` via
  norm-gap inequality (`norm γ₂ ≠ norm γ₁`) and Lucas-Waring trace divisibility (`norm γ₂ = norm γ₁`).
-/

namespace EuclideanCatalan

open QInt

/-! ### Section 1: Unit-Base Classification Across Classical and Signed Scopes (Theorem 1.2) -/

theorem param_sqrt2 : IsThreeRingParam 0 2 := .inl ⟨rfl, rfl⟩
theorem param_omega7 : IsThreeRingParam 1 2 := .inr (.inl ⟨rfl, rfl⟩)
theorem param_omega11 : IsThreeRingParam 1 3 := .inr (.inr ⟨rfl, rfl⟩)

theorem unit_pow_pm_one {t c : Int} (hP : IsThreeRingParam t c)
    {u : QInt t c} (hu : IsUnitQ u) : ∀ k : Nat, u ^ k = 1 ∨ u ^ k = -1 := by
  rcases (isUnitQ_iff_pm_one hP u).mp hu with rfl | rfl
  · intro k; exact .inl (one_pow k)
  · intro k
    induction k with
    | zero => exact .inl rfl
    | succ m ih =>
      rw [pow_succ]
      rcases ih with h1 | hm1
      · right; rw [h1, one_mul]
      · left; rw [hm1, neg_one_mul_neg_one]

theorem int_pow_eq_four {x : Int} {n : Nat} (hx : 1 ≤ x) (hn : 2 ≤ n) (h : x ^ n = 4) :
    x = 2 ∧ n = 2 := by
  by_cases hx1 : x = 1
  · rw [hx1, int_one_pow] at h; omega
  · by_cases hx3 : 3 ≤ x
    · obtain ⟨d, rfl⟩ : ∃ d, n = 2 + d := ⟨n - 2, by omega⟩
      rw [int_pow_add] at h
      have h32 : (9 : Int) ≤ x ^ (2 : Nat) := by
        have : x ^ (2 : Nat) = x * x := by simp [Int.pow_succ]
        rw [this]; exact int_sq_ge_of_ge (by decide) hx3
      have hd1 : 1 ≤ x ^ d := int_pow_ge_one hx d
      have := Int.mul_le_mul h32 hd1 (by decide) (by omega)
      omega
    · have hx2 : x = 2 := by omega
      refine ⟨hx2, ?_⟩
      rw [hx2] at h
      by_cases hn3 : 3 ≤ n
      · obtain ⟨d, rfl⟩ : ∃ d, n = 3 + d := ⟨n - 3, by omega⟩
        rw [int_pow_add] at h
        have h23 : (2 : Int) ^ (3 : Nat) = 8 := by decide
        have hd1 : 1 ≤ (2 : Int) ^ d := int_pow_ge_one (by decide) d
        rw [h23] at h; omega
      · omega

theorem sqrt2_norm_eq_two {z : ZSqrtNeg2} (h : norm z = 2) :
    z = ⟨0, 1⟩ ∨ z = ⟨0, -1⟩ := by
  unfold norm at h; simp at h
  have hre_nn := int_sq_nonneg z.re
  have him_le1 : -1 ≤ z.im ∧ z.im ≤ 1 := by
    constructor
    · by_contra hlt; have := int_sq_ge_of_le_neg (a := 2) (by decide) (by omega : z.im ≤ -2); grind
    · by_contra hgt; have := int_sq_ge_of_ge (a := 2) (by decide) (by omega : 2 ≤ z.im); grind
  have him_c : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by omega
  rcases him_c with hm1 | h0 | hp1
  · right
    have hre0 : z.re = 0 := int_sq_eq_zero (by rw [hm1] at h; omega)
    exact QInt.ext hre0 hm1
  · exfalso
    rw [h0] at h
    by_cases hge2 : 2 ≤ z.re
    · have := int_sq_ge_of_ge (by decide) hge2; omega
    · by_cases hle2 : z.re ≤ -2
      · have := int_sq_ge_of_le_neg (a := 2) (by decide) hle2; omega
      · have hc : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 := by omega
        rcases hc with h1 | h1 | h1 <;> rw [h1] at h <;> omega
  · left
    have hre0 : z.re = 0 := int_sq_eq_zero (by rw [hp1] at h; omega)
    exact QInt.ext hre0 hp1

theorem omega7_norm_eq_two_sq_im_ne_zero {z : ZOmega7} (h : norm z = 2) :
    (z ^ (2 : Nat)).im ≠ 0 := by
  have h4 := four_mul_norm z
  rw [h] at h4
  change 8 = (trace z) * (trace z) + 7 * (z.im * z.im) at h4
  have htr_nn := int_sq_nonneg (trace z)
  have him_le1 : -1 ≤ z.im ∧ z.im ≤ 1 := by
    constructor
    · by_contra hlt; have := int_sq_ge_of_le_neg (a := 2) (by decide) (by omega : z.im ≤ -2); grind
    · by_contra hgt; have := int_sq_ge_of_ge (a := 2) (by decide) (by omega : 2 ≤ z.im); grind
  have him_c : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by omega
  rcases him_c with hm1 | h0 | hp1
  · rw [hm1] at h4
    have htr1 : (trace z - 1) * (trace z + 1) = 0 := by grind
    rcases Int.mul_eq_zero.mp htr1 with hp | hm
    · have hre : z.re = 1 := by unfold trace at hp; rw [hm1] at hp; omega
      have hz : z = ⟨1, -1⟩ := QInt.ext hre hm1
      rw [hz]; decide
    · have hre : z.re = 0 := by unfold trace at hm; rw [hm1] at hm; omega
      have hz : z = ⟨0, -1⟩ := QInt.ext hre hm1
      rw [hz]; decide
  · exfalso
    unfold trace at h4; rw [h0] at h4; simp at h4
    have hre2 : z.re * z.re = 2 := by grind
    by_cases hge2 : 2 ≤ z.re
    · have := int_sq_ge_of_ge (by decide) hge2; omega
    · by_cases hle2 : z.re ≤ -2
      · have := int_sq_ge_of_le_neg (a := 2) (by decide) hle2; omega
      · have hc : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 := by omega
        rcases hc with h1 | h1 | h1 <;> rw [h1] at hre2 <;> omega
  · rw [hp1] at h4
    have htr1 : (trace z - 1) * (trace z + 1) = 0 := by grind
    rcases Int.mul_eq_zero.mp htr1 with hp | hm
    · have hre : z.re = 0 := by unfold trace at hp; rw [hp1] at hp; omega
      have hz : z = ⟨0, 1⟩ := QInt.ext hre hp1
      rw [hz]; decide
    · have hre : z.re = -1 := by unfold trace at hm; rw [hp1] at hm; omega
      have hz : z = ⟨-1, 1⟩ := QInt.ext hre hp1
      rw [hz]; decide

theorem omega7_no_first_unit {m n : Nat} {ε δ : Int} {α β : ZOmega7}
    (_hm : 2 ≤ m) (hn : 2 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (_hα : α ≠ 0) (hβ : β ≠ 0)
    (heq : ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1) : ¬IsUnitQ α := by
  intro huα
  have hterm1 : ofInt ε * (α ^ m) = 1 ∨ ofInt ε * (α ^ m) = -1 := by
    rcases unit_pow_pm_one param_omega7 huα m with h1 | hm1 <;>
      rcases hε with rfl | rfl
    · left; rw [h1]; decide
    · right; rw [h1]; decide
    · right; rw [hm1]; decide
    · left; rw [hm1]; decide
  rcases hterm1 with h1 | hm1
  · rw [h1] at heq
    have hβ0 : β ^ n = 0 := by
      rcases hδ with rfl | rfl
      · apply QInt.ext
        · have := congrArg QInt.re heq; simp at this ⊢; omega
        · have := congrArg QInt.im heq; simp at this ⊢; omega
      · apply QInt.ext
        · have := congrArg QInt.re heq; simp at this ⊢; omega
        · have := congrArg QInt.im heq; simp at this ⊢; omega
    exact pow_ne_zero param_omega7 hβ n hβ0
  · rw [hm1] at heq
    have hδβ : ofInt δ * (β ^ n) = ofInt 2 := by
      apply QInt.ext
      · have := congrArg QInt.re heq; simp at this ⊢; omega
      · have := congrArg QInt.im heq; simp at this ⊢; omega
    have hn4 : (norm β) ^ n = 4 := by
      have hnm := congrArg norm hδβ
      rw [norm_mul, norm_ofInt, norm_pow, norm_ofInt] at hnm
      have hδ2 : δ * δ = 1 := by rcases hδ with rfl | rfl <;> rfl
      rw [hδ2, Int.one_mul] at hnm; exact hnm
    have ⟨hnβ2, hn_eq2⟩ := int_pow_eq_four (norm_pos param_omega7 hβ) hn hn4
    subst hn_eq2
    have him0 : (β ^ (2 : Nat)).im = 0 := by
      have him := congrArg QInt.im hδβ
      rw [mul_im, ofInt_re, ofInt_im, ofInt_im] at him
      rcases hδ with rfl | rfl <;> omega
    exact omega7_norm_eq_two_sq_im_ne_zero hnβ2 him0

theorem omega11_no_first_unit {m n : Nat} {ε δ : Int} {α β : ZOmega11}
    (_hm : 2 ≤ m) (hn : 2 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (_hα : α ≠ 0) (hβ : β ≠ 0)
    (heq : ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1) : ¬IsUnitQ α := by
  intro huα
  have hterm1 : ofInt ε * (α ^ m) = 1 ∨ ofInt ε * (α ^ m) = -1 := by
    rcases unit_pow_pm_one param_omega11 huα m with h1 | hm1 <;>
      rcases hε with rfl | rfl
    · left; rw [h1]; decide
    · right; rw [h1]; decide
    · right; rw [hm1]; decide
    · left; rw [hm1]; decide
  rcases hterm1 with h1 | hm1
  · rw [h1] at heq
    have hβ0 : β ^ n = 0 := by
      rcases hδ with rfl | rfl
      · apply QInt.ext
        · have := congrArg QInt.re heq; simp at this ⊢; omega
        · have := congrArg QInt.im heq; simp at this ⊢; omega
      · apply QInt.ext
        · have := congrArg QInt.re heq; simp at this ⊢; omega
        · have := congrArg QInt.im heq; simp at this ⊢; omega
    exact pow_ne_zero param_omega11 hβ n hβ0
  · rw [hm1] at heq
    have hδβ : ofInt δ * (β ^ n) = ofInt 2 := by
      apply QInt.ext
      · have := congrArg QInt.re heq; simp at this ⊢; omega
      · have := congrArg QInt.im heq; simp at this ⊢; omega
    have hn4 : (norm β) ^ n = 4 := by
      have hnm := congrArg norm hδβ
      rw [norm_mul, norm_ofInt, norm_pow, norm_ofInt] at hnm
      have hδ2 : δ * δ = 1 := by rcases hδ with rfl | rfl <;> rfl
      rw [hδ2, Int.one_mul] at hnm; exact hnm
    have ⟨hnβ2, _⟩ := int_pow_eq_four (norm_pos param_omega11 hβ) hn hn4
    exact omega11_norm_ne_two β hnβ2

/-- **Theorem 1.2 (Unconditional)**: Unit and mixed unit/non-unit solution trichotomy across the 3 rings. -/
theorem thm2_unit_and_mixed_trichotomy :
    (∀ {m n : Nat} {α β : ZSqrtNeg2}, 2 ≤ m → 2 ≤ n → α ≠ 0 → β ≠ 0 →
      ((α ^ m - β ^ n = 1 ∧ (IsUnitQ α ∨ IsUnitQ β)) ↔
       ((∃ k : Nat, 1 ≤ k ∧ m = 2 * k + 1) ∧ n = 2 ∧ α = ⟨-1, 0⟩ ∧ (β = ⟨0, 1⟩ ∨ β = ⟨0, -1⟩)))) ∧
    (∀ {m n : Nat} {ε δ : Int} {α β : ZOmega7}, 2 ≤ m → 2 ≤ n → IsSign ε → IsSign δ →
      α ≠ 0 → β ≠ 0 → ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1 →
      ¬IsUnitQ α ∧ ¬IsUnitQ β ∧ 2 ≤ norm α ∧ 2 ≤ norm β) ∧
    (∀ {m n : Nat} {ε δ : Int} {α β : ZOmega11}, 2 ≤ m → 2 ≤ n → IsSign ε → IsSign δ →
      α ≠ 0 → β ≠ 0 → ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1 →
      ¬IsUnitQ α ∧ ¬IsUnitQ β ∧ 3 ≤ norm α ∧ 3 ≤ norm β) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n α β hm hn hα hβ
    constructor
    · rintro ⟨heq, hu⟩
      rcases hu with huα | huβ
      · rcases (isUnitQ_iff_pm_one param_sqrt2 α).mp huα with rfl | rfl
        · rw [one_pow] at heq
          have hβ0 : β ^ n = 0 := by
            apply QInt.ext
            · have := congrArg QInt.re heq; simp at this ⊢; omega
            · have := congrArg QInt.im heq; simp at this ⊢; omega
          exact absurd hβ0 (pow_ne_zero param_sqrt2 hβ n)
        · by_cases hev : m % 2 = 0
          · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
            rw [neg_pow_even 1 k, one_pow] at heq
            have hβ0 : β ^ n = 0 := by
              apply QInt.ext
              · have := congrArg QInt.re heq; simp at this ⊢; omega
              · have := congrArg QInt.im heq; simp at this ⊢; omega
            exact absurd hβ0 (pow_ne_zero param_sqrt2 hβ n)
          · obtain ⟨k, hk_eq⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
            have hk1 : 1 ≤ k := by omega
            rw [hk_eq, neg_pow_odd 1 k, one_pow] at heq
            have hβn : β ^ n = ofInt (-2) := by
              apply QInt.ext
              · have := congrArg QInt.re heq; simp at this ⊢; omega
              · have := congrArg QInt.im heq; simp at this ⊢; omega
            have hn4 : (norm β) ^ n = 4 := by
              have hnm := congrArg norm hβn; rw [norm_pow] at hnm; exact hnm
            have ⟨hnβ2, hn_eq2⟩ := int_pow_eq_four (norm_pos param_sqrt2 hβ) hn hn4
            exact ⟨⟨k, hk1, hk_eq⟩, hn_eq2, rfl, sqrt2_norm_eq_two hnβ2⟩
      · exfalso
        rcases unit_pow_pm_one param_sqrt2 huβ n with h1 | hm1
        · rw [h1] at heq
          have hαm : α ^ m = ofInt 2 := by
            apply QInt.ext
            · have := congrArg QInt.re heq; simp at this ⊢; omega
            · have := congrArg QInt.im heq; simp at this ⊢; omega
          have hm4 : (norm α) ^ m = 4 := by
            have hnm := congrArg norm hαm; rw [norm_pow] at hnm; exact hnm
          have ⟨hnα2, hm_eq2⟩ := int_pow_eq_four (norm_pos param_sqrt2 hα) hm hm4
          subst hm_eq2
          rcases sqrt2_norm_eq_two hnα2 with rfl | rfl <;> revert hαm <;> decide
        · rw [hm1] at heq
          have hα0 : α ^ m = 0 := by
            apply QInt.ext
            · have := congrArg QInt.re heq; simp at this ⊢; omega
            · have := congrArg QInt.im heq; simp at this ⊢; omega
          exact pow_ne_zero param_sqrt2 hα m hα0
    · rintro ⟨⟨k, _hk1, rfl⟩, rfl, rfl, hβ_cases⟩
      have hm1_eq : (⟨-1, 0⟩ : ZSqrtNeg2) = -1 := rfl
      refine ⟨?_, .inl ⟨-1, by decide⟩⟩
      rw [hm1_eq, neg_pow_odd 1 k, one_pow]
      rcases hβ_cases with rfl | rfl <;> decide
  · intro m n ε δ α β hm hn hε hδ hα hβ heq
    have hnuα := omega7_no_first_unit hm hn hε hδ hα hβ heq
    have hnuβ := omega7_no_first_unit hn hm hδ hε hβ hα (by rw [add_comm]; exact heq)
    exact ⟨hnuα, hnuβ, norm_ge_two_of_nonunit param_omega7 hα hnuα,
           norm_ge_two_of_nonunit param_omega7 hβ hnuβ⟩
  · intro m n ε δ α β hm hn hε hδ hα hβ heq
    have hnuα := omega11_no_first_unit hm hn hε hδ hα hβ heq
    have hnuβ := omega11_no_first_unit hn hm hδ hε hβ hα (by rw [add_comm]; exact heq)
    have hnα2 := norm_ge_two_of_nonunit param_omega11 hα hnuα
    have hnβ2 := norm_ge_two_of_nonunit param_omega11 hβ hnuβ
    have hnα_ne2 := omega11_norm_ne_two α
    have hnβ_ne2 := omega11_norm_ne_two β
    exact ⟨hnuα, hnuβ, by omega, by omega⟩

/-! ### Section 2: Even-Even Impossibility vs Plus-Signed Pell Infinitude (Theorem 1.3) -/

def pellStep (p0 q0 d : Int) : Nat → Int × Int
  | 0 => (p0, q0)
  | n + 1 =>
    let ab := pellStep p0 q0 d n
    (p0 * ab.1 + d * q0 * ab.2, q0 * ab.1 + p0 * ab.2)

theorem pellStep_spec {p0 q0 d : Int}
    (hp0 : 3 ≤ p0) (hq0 : 2 ≤ q0) (hd : 2 ≤ d) (hbase : p0 * p0 - d * (q0 * q0) = 1) :
    ∀ n : Nat,
      let ab := pellStep p0 q0 d n
      ab.1 * ab.1 - d * (ab.2 * ab.2) = 1 ∧
      ((n + 1 : Nat) : Int) ≤ ab.1 ∧
      ((n + 1 : Nat) : Int) ≤ ab.2
  | 0 => by dsimp [pellStep]; exact ⟨hbase, by omega, by omega⟩
  | n + 1 => by
    have ⟨heq, ha, hb⟩ := pellStep_spec hp0 hq0 hd hbase n
    dsimp [pellStep] at heq ha hb ⊢
    let a := (pellStep p0 q0 d n).1
    let b := (pellStep p0 q0 d n).2
    refine ⟨?_, ?_, ?_⟩
    · have hid : (p0 * a + d * q0 * b) * (p0 * a + d * q0 * b) -
          d * ((q0 * a + p0 * b) * (q0 * a + p0 * b)) =
          (p0 * p0 - d * (q0 * q0)) * (a * a - d * (b * b)) := by dsimp [a, b]; grind
      dsimp [a, b] at hid
      rw [hid, hbase, heq]; rfl
    · have h1 : 3 * a ≤ p0 * a := Int.mul_le_mul_of_nonneg_right hp0 (by dsimp [a]; omega)
      have h2 : 0 ≤ d * q0 * b :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by dsimp [b]; omega)
      dsimp [a, b] at h1 h2; omega
    · have h1 : 2 * a ≤ q0 * a := Int.mul_le_mul_of_nonneg_right hq0 (by dsimp [a]; omega)
      have h2 : 3 * b ≤ p0 * b := Int.mul_le_mul_of_nonneg_right hp0 (by dsimp [b]; omega)
      dsimp [a, b] at h1 h2; omega

/-- **Theorem 1.3 (Unconditional)**: Classical even-even impossibility vs plus-signed Pell infinitude. -/
theorem thm3_even_even_and_pell_dichotomy {t c : Int} (hP : IsThreeRingParam t c) :
    (∀ {k l : Nat} {α β : QInt t c}, 1 ≤ k → 1 ≤ l → α ≠ 0 → β ≠ 0 →
      α ^ (2 * k) - β ^ (2 * l) ≠ 1) ∧
    (∀ B : Int, ∃ α β : QInt t c, α ≠ 0 ∧ β ≠ 0 ∧ B ≤ norm α ∧ B ≤ norm β ∧
      α ^ (2 : Nat) + β ^ (2 : Nat) = 1) := by
  constructor
  · intro k l α β _hk _hl hα hβ heq
    let X := α ^ k
    let Y := β ^ l
    have hY_nz : Y ≠ 0 := pow_ne_zero hP hβ l
    have h2k : α ^ (2 * k) = X * X := by
      rw [show 2 * k = k + k from by omega, pow_add]
    have h2l : β ^ (2 * l) = Y * Y := by
      rw [show 2 * l = l + l from by omega, pow_add]
    have hfac : (X - Y) * (X + Y) = 1 := by
      rw [← heq, h2k, h2l]; apply QInt.ext <;> simp <;> grind
    rcases (isUnitQ_iff_pm_one hP (X - Y)).mp ⟨X + Y, hfac⟩ with h1 | hm1
    · rw [h1, one_mul] at hfac
      apply hY_nz
      apply QInt.ext
      · have r1 := congrArg QInt.re h1; have r2 := congrArg QInt.re hfac; simp at r1 r2 ⊢; omega
      · have i1 := congrArg QInt.im h1; have i2 := congrArg QInt.im hfac; simp at i1 i2 ⊢; omega
    · rw [hm1] at hfac
      have hsum : X + Y = -1 := by
        have hmul := congrArg (fun w => (-1 : QInt t c) * w) hfac
        change (-1 : QInt t c) * ((-1) * (X + Y)) = (-1) * 1 at hmul
        rw [← mul_assoc, neg_one_mul_neg_one, one_mul, mul_one] at hmul
        exact hmul
      apply hY_nz
      apply QInt.ext
      · have r1 := congrArg QInt.re hm1; have r2 := congrArg QInt.re hsum; simp at r1 r2 ⊢; omega
      · have i1 := congrArg QInt.im hm1; have i2 := congrArg QInt.im hsum; simp at i1 i2 ⊢; omega
  · intro B
    let n := B.toNat
    have hBn : B ≤ ((n + 1 : Nat) : Int) := by dsimp [n]; omega
    have h1_le_n1 : (1 : Int) ≤ ((n + 1 : Nat) : Int) := by omega
    rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have ⟨hpell, ha, hb⟩ := pellStep_spec (p0 := 3) (q0 := 2) (d := 2)
        (by decide) (by decide) (by decide) (by decide) n
      let a := (pellStep 3 2 2 n).1
      let b := (pellStep 3 2 2 n).2
      refine ⟨⟨a, 0⟩, ⟨0, b⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro h0; have := congrArg QInt.re h0; simp [a] at this ha; omega
      · intro h0; have := congrArg QInt.im h0; simp [b] at this hb; omega
      · unfold norm; simp [a]
        have := Int.mul_le_mul_of_nonneg_left (by dsimp [a]; omega : (1 : Int) ≤ a) (by dsimp [a]; omega : 0 ≤ a)
        dsimp [a] at this; omega
      · unfold norm; simp [b]
        have := Int.mul_le_mul_of_nonneg_left (by dsimp [b]; omega : (1 : Int) ≤ b) (by dsimp [b]; omega : 0 ≤ b)
        dsimp [b] at this; grind
      · rw [pow_two, pow_two]; apply QInt.ext <;> simp [a, b] <;> grind
    · have ⟨hpell, ha, hb⟩ := pellStep_spec (p0 := 8) (q0 := 3) (d := 7)
        (by decide) (by decide) (by decide) (by decide) n
      let a := (pellStep 8 3 7 n).1
      let b := (pellStep 8 3 7 n).2
      refine ⟨⟨a, 0⟩, ⟨-b, 2 * b⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro h0; have := congrArg QInt.re h0; simp [a] at this ha; omega
      · intro h0; have := congrArg QInt.re h0; simp [b] at this hb; omega
      · unfold norm; simp [a]
        have := Int.mul_le_mul_of_nonneg_left (by dsimp [a]; omega : (1 : Int) ≤ a) (by dsimp [a]; omega : 0 ≤ a)
        dsimp [a] at this; omega
      · have hnm : norm (⟨-b, 2 * b⟩ : ZOmega7) = 7 * (b * b) := by unfold norm; simp; grind
        rw [hnm]
        have := Int.mul_le_mul_of_nonneg_left (by dsimp [b]; omega : (1 : Int) ≤ b) (by dsimp [b]; omega : 0 ≤ b)
        dsimp [b] at this ⊢; omega
      · rw [pow_two, pow_two]; apply QInt.ext <;> simp [a, b] <;> grind
    · have ⟨hpell, ha, hb⟩ := pellStep_spec (p0 := 10) (q0 := 3) (d := 11)
        (by decide) (by decide) (by decide) (by decide) n
      let a := (pellStep 10 3 11 n).1
      let b := (pellStep 10 3 11 n).2
      refine ⟨⟨a, 0⟩, ⟨-b, 2 * b⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro h0; have := congrArg QInt.re h0; simp [a] at this ha; omega
      · intro h0; have := congrArg QInt.re h0; simp [b] at this hb; omega
      · unfold norm; simp [a]
        have := Int.mul_le_mul_of_nonneg_left (by dsimp [a]; omega : (1 : Int) ≤ a) (by dsimp [a]; omega : 0 ≤ a)
        dsimp [a] at this; omega
      · have hnm : norm (⟨-b, 2 * b⟩ : ZOmega11) = 11 * (b * b) := by unfold norm; simp; grind
        rw [hnm]
        have := Int.mul_le_mul_of_nonneg_left (by dsimp [b]; omega : (1 : Int) ≤ b) (by dsimp [b]; omega : 0 ≤ b)
        dsimp [b] at this ⊢; omega
      · rw [pow_two, pow_two]; apply QInt.ext <;> simp [a, b] <;> grind

/-! ### Section 3: Binomials, Finite Sums, Lucas-Waring Identities & Equal Odd Exponents (Theorem 1.4) -/

def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => binom n k + binom n (k + 1)

@[simp] theorem binom_zero_right : ∀ n : Nat, binom n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem binom_gt : ∀ n k : Nat, n < k → binom n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp [binom, binom_gt n k (by omega), binom_gt n (k + 1) (by omega)]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by simp [binom, binom_self n, binom_gt n (n + 1) (by omega)]

theorem binom_one_right : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n + 1 => by simp [binom, binom_one_right n]; omega

theorem succ_mul_binom : ∀ n k : Nat, (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k
  | 0, 0 => rfl
  | 0, _ + 1 => by simp [binom]
  | n + 1, 0 => by simp [binom, binom_one_right]; omega
  | n + 1, k + 1 => by
    have ih1 := succ_mul_binom n k
    have ih2 := succ_mul_binom n (k + 1)
    change (k + 2) * (binom (n + 1) (k + 1) + binom (n + 1) (k + 2)) =
        (n + 2) * (binom n k + binom n (k + 1))
    have h1 : (k + 2) * binom (n + 1) (k + 1) =
        (k + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) := by grind
    rw [Nat.left_distrib, h1, ih1, ih2]
    change (n + 1) * binom n k + (binom n k + binom n (k + 1)) + (n + 1) * binom n (k + 1) =
        (n + 2) * (binom n k + binom n (k + 1))
    grind

theorem binom_even_pair_identity {p k : Nat} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    k * (2 * k - 1) * binom p (2 * k) = binom p 2 * binom (p - 2) (2 * k - 2) := by
  obtain ⟨p2, rfl⟩ : ∃ p2, p = p2 + 2 := ⟨p - 2, by omega⟩
  obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by omega⟩
  have h1 := succ_mul_binom (p2 + 1) (2 * k1 + 1)
  have h2 := succ_mul_binom p2 (2 * k1)
  have hb2 := succ_mul_binom (p2 + 1) 1
  rw [binom_one_right (p2 + 1)] at hb2
  have hsub1 : 2 * (k1 + 1) - 1 = 2 * k1 + 1 := by omega
  have hsub2 : (p2 + 2) - 2 = p2 := by omega
  have hsub3 : 2 * (k1 + 1) - 2 = 2 * k1 := by omega
  have hsub4 : 2 * (k1 + 1) = 2 * k1 + 2 := by omega
  rw [hsub1, hsub2, hsub3, hsub4]
  have h2mul : 2 * ((k1 + 1) * (2 * k1 + 1) * binom (p2 + 2) (2 * k1 + 2)) =
      2 * (binom (p2 + 2) 2 * binom p2 (2 * k1)) := by
    have lhs_rw : 2 * ((k1 + 1) * (2 * k1 + 1) * binom (p2 + 2) (2 * k1 + 2)) =
        (2 * k1 + 1) * ((2 * k1 + 2) * binom (p2 + 2) (2 * k1 + 2)) := by grind
    rw [lhs_rw, h1]
    have mid_rw : (2 * k1 + 1) * ((p2 + 2) * binom (p2 + 1) (2 * k1 + 1)) =
        (p2 + 2) * ((2 * k1 + 1) * binom (p2 + 1) (2 * k1 + 1)) := by grind
    rw [mid_rw, h2]
    have rhs_rw : (p2 + 2) * ((p2 + 1) * binom p2 (2 * k1)) =
        ((p2 + 2) * (p2 + 1)) * binom p2 (2 * k1) := by grind
    rw [rhs_rw, ← hb2]; grind
  omega

def sumQ {t c : Int} : Nat → (Nat → QInt t c) → QInt t c
  | 0, _ => 0
  | n + 1, f => sumQ n f + f n

@[simp] theorem sumQ_zero {t c : Int} (f : Nat → QInt t c) : sumQ 0 f = 0 := rfl
@[simp] theorem sumQ_succ {t c : Int} (n : Nat) (f : Nat → QInt t c) :
    sumQ (n + 1) f = sumQ n f + f n := rfl

theorem sumQ_add {t c : Int} (n : Nat) (f g : Nat → QInt t c) :
    sumQ n (fun j => f j + g j) = sumQ n f + sumQ n g := by
  induction n with
  | zero => simp [add_zero]
  | succ k ih => simp [ih]; apply QInt.ext <;> simp <;> omega

theorem sumQ_mul_right {t c : Int} (n : Nat) (f : Nat → QInt t c) (w : QInt t c) :
    (sumQ n f) * w = sumQ n (fun j => f j * w) := by
  induction n with
  | zero => simp [zero_mul]
  | succ k ih => rw [sumQ_succ, right_distrib, ih, sumQ_succ]

theorem sumQ_shift_one {t c : Int} (n : Nat) (f : Nat → QInt t c) :
    sumQ (n + 1) f = f 0 + sumQ n (fun j => f (j + 1)) := by
  induction n with
  | zero => simp [zero_add, add_zero]
  | succ k ih => rw [sumQ_succ (k + 1) f, ih, sumQ_succ k, add_assoc]

theorem sumQ_congr {t c : Int} {n : Nat} {f g : Nat → QInt t c}
    (h : ∀ j : Nat, j < n → f j = g j) : sumQ n f = sumQ n g := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumQ_succ, sumQ_succ, ih (fun j hj => h j (by omega)), h k (by omega)]

theorem qint_binomial {t c : Int} (x y : QInt t c) :
    ∀ n : Nat, (x + y) ^ n =
      sumQ (n + 1) (fun j => ofInt (Int.ofNat (binom n j)) * (x ^ (n - j)) * (y ^ j))
  | 0 => by change (1 : QInt t c) = 0 + ofInt 1 * 1 * 1; apply QInt.ext <;> simp
  | n + 1 => by
    rw [pow_succ, qint_binomial x y n, left_distrib, sumQ_mul_right, sumQ_mul_right]
    have hlhs1 := sumQ_shift_one n (fun j => ofInt (Int.ofNat (binom n j)) * (x ^ (n - j)) * (y ^ j) * x)
    have hlhs2 := sumQ_succ n (fun j => ofInt (Int.ofNat (binom n j)) * (x ^ (n - j)) * (y ^ j) * y)
    have hrhs1 := sumQ_succ (n + 1) (fun j => ofInt (Int.ofNat (binom (n + 1) j)) * (x ^ ((n + 1) - j)) * (y ^ j))
    have hrhs2 := sumQ_shift_one n (fun j => ofInt (Int.ofNat (binom (n + 1) j)) * (x ^ ((n + 1) - j)) * (y ^ j))
    rw [hlhs1, hlhs2, hrhs1, hrhs2]
    have h0 : ofInt (Int.ofNat (binom n 0)) * (x ^ (n - 0)) * (y ^ 0) * x =
        ofInt (Int.ofNat (binom (n + 1) 0)) * (x ^ ((n + 1) - 0)) * (y ^ 0) := by
      rw [binom_zero_right, binom_zero_right, Nat.sub_zero, Nat.sub_zero,
          pow_zero, mul_one, mul_one, pow_succ]
      exact mul_assoc _ _ _
    have hlast : ofInt (Int.ofNat (binom n n)) * (x ^ (n - n)) * (y ^ n) * y =
        ofInt (Int.ofNat (binom (n + 1) (n + 1))) * (x ^ ((n + 1) - (n + 1))) * (y ^ (n + 1)) := by
      rw [binom_self n, binom_self (n + 1), Nat.sub_self, Nat.sub_self, pow_zero, pow_succ y n]
      exact mul_assoc _ _ _
    have hmid :
        sumQ n (fun j => ofInt (Int.ofNat (binom n (j + 1))) * (x ^ (n - (j + 1))) * (y ^ (j + 1)) * x) +
        sumQ n (fun j => ofInt (Int.ofNat (binom n j)) * (x ^ (n - j)) * (y ^ j) * y) =
        sumQ n (fun j =>
          ofInt (Int.ofNat (binom (n + 1) (j + 1))) * (x ^ ((n + 1) - (j + 1))) * (y ^ (j + 1))) := by
      rw [← sumQ_add]
      apply sumQ_congr
      intro j hj
      have hsub : n - j = (n - (j + 1)) + 1 := by omega
      have hsub2 : (n + 1) - (j + 1) = n - j := by omega
      rw [hsub2, hsub, pow_succ x (n - (j + 1)), pow_succ y j]
      let A := x ^ (n - (j + 1))
      let B := y ^ j
      let c1 := Int.ofNat (binom n (j + 1))
      let c2 := Int.ofNat (binom n j)
      have hc_add : Int.ofNat (binom (n + 1) (j + 1)) = c2 + c1 := rfl
      rw [hc_add]
      change ofInt c1 * A * (B * y) * x + ofInt c2 * (A * x) * B * y =
          ofInt (c2 + c1) * (A * x) * (B * y)
      have h1 : ofInt c1 * A * (B * y) * x = ofInt c1 * ((A * x) * (B * y)) := by
        rw [mul_assoc (ofInt c1 * A) (B * y) x, mul_comm (B * y) x,
            mul_assoc (ofInt c1) A (x * (B * y)), ← mul_assoc A x (B * y)]
      have h2 : ofInt c2 * (A * x) * B * y = ofInt c2 * ((A * x) * (B * y)) := by
        rw [mul_assoc (ofInt c2 * (A * x)) B y, mul_assoc (ofInt c2) (A * x) (B * y)]
      rw [h1, h2, ← right_distrib, ← ofInt_add, Int.add_comm c1 c2, ← mul_assoc]
    rw [h0, hlast, ← hmid]
    apply QInt.ext <;> simp <;> omega

/-- Norm-gap inequality `(n2^k - n1^k)² > 2 * (n2^k + n1^k)` for `1 ≤ n1 < n2` and `3 ≤ k`. -/
theorem pow_diff_ge_three_base {n1 n2 : Int} (hn1 : 1 ≤ n1) (hlt : n1 < n2) :
    ∀ k : Nat, 3 ≤ k → 3 * (n1 ^ (k - 1)) + 4 ≤ n2 ^ k - n1 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by
    change 3 * (n1 ^ (2 : Nat)) + 4 ≤ n2 ^ (3 : Nat) - n1 ^ (3 : Nat)
    have hle : n1 + 1 ≤ n2 := by omega
    have hp3 : (n1 + 1) ^ (3 : Nat) ≤ n2 ^ (3 : Nat) := int_pow_ge_of_ge (by omega) hle 3
    have hexp : (n1 + 1) ^ (3 : Nat) - n1 ^ (3 : Nat) - (3 * (n1 ^ (2 : Nat)) + 4) =
        3 * n1 - 3 := by simp [Int.pow_succ]; grind
    omega
  | m + 4, _ => by
    have ih := pow_diff_ge_three_base hn1 hlt (m + 3) (by omega)
    have hsub_ih : (m + 3) - 1 = m + 2 := by omega
    rw [hsub_ih] at ih
    have hdecomp : n2 ^ (m + 4) - n1 ^ (m + 4) =
        n2 * (n2 ^ (m + 3) - n1 ^ (m + 3)) + (n2 - n1) * (n1 ^ (m + 3)) := by
      rw [Int.pow_succ n2 (m + 3), Int.pow_succ n1 (m + 3)]; grind
    have hle : n1 + 1 ≤ n2 := by omega
    have h1 : 1 ≤ n1 ^ (m + 2) := int_pow_ge_one hn1 (m + 2)
    have h2 : 1 ≤ n1 ^ (m + 3) := int_pow_ge_one hn1 (m + 3)
    have hmul : (n1 + 1) * (3 * (n1 ^ (m + 2)) + 4) ≤ n2 * (n2 ^ (m + 3) - n1 ^ (m + 3)) :=
      Int.mul_le_mul hle ih (by omega) (by omega)
    have hexp : (n1 + 1) * (3 * (n1 ^ (m + 2)) + 4) =
        3 * (n1 ^ (m + 3)) + 3 * (n1 ^ (m + 2)) + 4 * n1 + 4 := by
      rw [Int.pow_succ n1 (m + 2)]; grind
    have hrem_nn : 0 ≤ (n2 - n1) * (n1 ^ (m + 3)) := Int.mul_nonneg (by omega) (by omega)
    have hsub_idx : (m + 4) - 1 = m + 3 := by omega
    rw [hsub_idx, hdecomp]; omega

theorem pow_gap_gt_two_sum {n1 n2 : Int} {k : Nat}
    (hn1 : 1 ≤ n1) (hlt : n1 < n2) (hk : 3 ≤ k) :
    2 * (n2 ^ k + n1 ^ k) < (n2 ^ k - n1 ^ k) * (n2 ^ k - n1 ^ k) := by
  let D := n2 ^ k - n1 ^ k
  let M := n1 ^ (k - 1)
  change 2 * (n2 ^ k + n1 ^ k) < D * D
  have hD_ge : 3 * M + 4 ≤ D := pow_diff_ge_three_base hn1 hlt k hk
  have hM_ge1 : 1 ≤ M := int_pow_ge_one hn1 (k - 1)
  have h2k : M * M = (n1 ^ k) * (n1 ^ (k - 2)) := by
    dsimp [M]; rw [← int_pow_add, ← int_pow_add]
    have hexp : (k - 1) + (k - 1) = k + (k - 2) := by omega
    rw [hexp]
  have hk2_ge1 : 1 ≤ n1 ^ (k - 2) := int_pow_ge_one hn1 (k - 2)
  have hnk_ge1 : 1 ≤ n1 ^ k := int_pow_ge_one hn1 k
  have hMM_ge : n1 ^ k ≤ M * M := by
    rw [h2k]
    have hmul1 := Int.mul_le_mul_of_nonneg_left hk2_ge1 (by omega : 0 ≤ n1 ^ k)
    rw [Int.mul_one] at hmul1; exact hmul1
  have hD_prod : (3 * M + 4) * (3 * M + 2) ≤ D * (D - 2) :=
    Int.mul_le_mul hD_ge (by omega) (by omega) (by omega)
  have hexp_prod : (3 * M + 4) * (3 * M + 2) = 9 * (M * M) + 18 * M + 8 := by grind
  have hident : D * D - 2 * (n2 ^ k + n1 ^ k) = D * (D - 2) - 4 * (n1 ^ k) := by
    dsimp [D]; grind
  omega

/-- Universal reverse-triangle identity for `y + 1` in `QInt t c`. -/
theorem norm_succ_diff_sq_id {t c : Int} (y : QInt t c) :
    2 * (norm (y + 1) + norm y) - 1 - (norm (y + 1) - norm y) * (norm (y + 1) - norm y) =
      (4 * c - t * t) * (y.im * y.im) := by
  unfold norm; simp; grind

theorem norm_succ_sub_norm {t c : Int} (y : QInt t c) :
    norm (y + 1) - norm y = trace y + 1 := by
  unfold norm trace; simp; grind

/-! ### Lucas Power-Sum Sequence `P_k(s, n)` & Zero-Division Waring Coefficients -/

def lucasP (s n : Int) : Nat → Int
  | 0 => 2
  | 1 => s
  | k + 2 => s * lucasP s n (k + 1) - n * lucasP s n k

theorem cayley_hamiltonQ {t c : Int} (z : QInt t c) :
    z * z = ofInt (trace z) * z - ofInt (norm z) := by
  apply QInt.ext <;> simp [trace, norm] <;> grind

theorem trace_pow_eq_lucasP {t c : Int} (z : QInt t c) :
    ∀ k : Nat, trace (z ^ k) = lucasP (trace z) (norm z) k
  | 0 => by unfold trace lucasP; simp
  | 1 => by rw [pow_one]; rfl
  | k + 2 => by
    have ih1 := trace_pow_eq_lucasP z k
    have ih2 := trace_pow_eq_lucasP z (k + 1)
    have hstep : z ^ (k + 2) = ofInt (trace z) * (z ^ (k + 1)) - ofInt (norm z) * (z ^ k) := by
      rw [pow_succ, pow_succ, mul_assoc, cayley_hamiltonQ z, mul_sub,
          ← mul_assoc, mul_comm (z ^ k) (ofInt (trace z)), mul_assoc, ← pow_succ,
          mul_comm (z ^ k) (ofInt (norm z))]
    have htr : trace (ofInt (trace z) * (z ^ (k + 1)) - ofInt (norm z) * (z ^ k)) =
        trace z * trace (z ^ (k + 1)) - norm z * trace (z ^ k) := by
      unfold trace; simp; grind
    rw [hstep, htr, ih2, ih1]; rfl

theorem trace_dvd_lucasP_odd (s n : Int) : ∀ m : Nat, s ∣ lucasP s n (2 * m + 1)
  | 0 => ⟨1, (Int.mul_one s).symm⟩
  | m + 1 => by
    rcases trace_dvd_lucasP_odd s n m with ⟨q, hq⟩
    have hidx : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [hidx]
    change s ∣ s * lucasP s n (2 * m + 2) - n * lucasP s n (2 * m + 1)
    rw [hq]
    exact ⟨lucasP s n (2 * m + 2) - n * q, by grind⟩

theorem lucasP_one_mod_n (n : Int) : ∀ k : Nat, 1 ≤ k → n ∣ (lucasP 1 n k - 1)
  | 0, h => by omega
  | 1, _ => ⟨0, by simp [lucasP]⟩
  | 2, _ => ⟨-2, by change 1 * 1 - n * 2 - 1 = n * (-2); grind⟩
  | k + 3, _ => by
    rcases lucasP_one_mod_n n (k + 2) (by omega) with ⟨q, hq⟩
    change n ∣ (1 * lucasP 1 n (k + 2) - n * lucasP 1 n (k + 1) - 1)
    exact ⟨q - lucasP 1 n (k + 1), by grind⟩

theorem lucasP_one_two_mod8 :
    ∀ m : Nat, 1 ≤ m →
      lucasP 1 2 (2 * m + 1) % 8 = 3 ∧ lucasP 1 2 (2 * m + 2) % 8 = 1
  | 0, h => by omega
  | 1, _ => by decide
  | m + 2, _ => by
    have ⟨ih1, ih2⟩ := lucasP_one_two_mod8 (m + 1) (by omega)
    have h1 : lucasP 1 2 (2 * (m + 2) + 1) =
        1 * lucasP 1 2 (2 * (m + 1) + 2) - 2 * lucasP 1 2 (2 * (m + 1) + 1) := rfl
    have h2 : lucasP 1 2 (2 * (m + 2) + 2) =
        1 * lucasP 1 2 (2 * (m + 2) + 1) - 2 * lucasP 1 2 (2 * (m + 1) + 2) := rfl
    rw [h2, h1]; omega

theorem lucasP_neg_one_parity (n : Int) :
    ∀ m : Nat,
      lucasP (-1) n (2 * m) = lucasP 1 n (2 * m) ∧
      lucasP (-1) n (2 * m + 1) = -lucasP 1 n (2 * m + 1)
  | 0 => ⟨rfl, rfl⟩
  | m + 1 => by
    have ⟨ihe, iho⟩ := lucasP_neg_one_parity n m
    have he1 : lucasP (-1) n (2 * (m + 1)) =
        (-1) * lucasP (-1) n (2 * m + 1) - n * lucasP (-1) n (2 * m) := rfl
    have he2 : lucasP 1 n (2 * (m + 1)) =
        1 * lucasP 1 n (2 * m + 1) - n * lucasP 1 n (2 * m) := rfl
    have ho1 : lucasP (-1) n (2 * (m + 1) + 1) =
        (-1) * lucasP (-1) n (2 * (m + 1)) - n * lucasP (-1) n (2 * m + 1) := rfl
    have ho2 : lucasP 1 n (2 * (m + 1) + 1) =
        1 * lucasP 1 n (2 * (m + 1)) - n * lucasP 1 n (2 * m + 1) := rfl
    refine ⟨?_, ?_⟩
    · rw [he1, he2, ihe, iho]; grind
    · rw [ho1, ho2, iho, he1, he2, ihe, iho]; grind

def waring (k j : Nat) : Nat :=
  if j = 0 then (if k = 0 then 2 else 1)
  else if 2 * j ≤ k then binom (k - j) j + binom (k - j - 1) (j - 1)
  else 0

theorem waring_gt_half {k j : Nat} (hj : 1 ≤ j) (hgt : k < 2 * j) : waring k j = 0 := by
  unfold waring
  have hj0 : ¬(j = 0) := by omega
  have hle : ¬(2 * j ≤ k) := by omega
  simp [hj0, hle]

theorem waring_rec (k m : Nat) :
    waring (k + 2) (m + 1) = waring (k + 1) (m + 1) + waring k m := by
  by_cases hm0 : m = 0
  · subst hm0
    by_cases hk0 : k = 0
    · subst hk0; decide
    · unfold waring
      have h1 : 2 * 1 ≤ k + 2 := by omega
      have h2 : 2 * 1 ≤ k + 1 := by omega
      simp [h1, h2, hk0, binom_one_right]
  · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    by_cases hgt : k + 2 < 2 * (r + 2)
    · rw [waring_gt_half (by omega) hgt,
          waring_gt_half (by omega) (by omega : k + 1 < 2 * (r + 2)),
          waring_gt_half (by omega) (by omega : k < 2 * (r + 1))]
    · by_cases heq1 : k = 2 * r + 2
      · subst heq1
        unfold waring
        have c1 : 2 * (r + 1 + 1) ≤ 2 * r + 2 + 2 := by omega
        have c2 : ¬(2 * (r + 1 + 1) ≤ 2 * r + 2 + 1) := by omega
        have c3 : 2 * (r + 1) ≤ 2 * r + 2 := by omega
        simp [c1, c2, c3]
        have s1 : 2 * r + 2 - r = (r + 1) + 1 := by omega
        have s3 : 2 * r + 1 - r = r + 1 := by omega
        rw [s1, s3, Nat.add_sub_cancel, Nat.add_sub_cancel, binom_self, binom_self, binom_self]
      · by_cases heq2 : k = 2 * r + 3
        · subst heq2
          have hbin1 : ∀ n : Nat, binom (n + 1) n = n + 1 := by
            intro n; induction n with
            | zero => decide
            | succ n' ih => simp [binom, ih, binom_self, binom_gt n' (n' + 1) (by omega)]
          unfold waring
          have c1 : 2 * (r + 1 + 1) ≤ 2 * r + 3 + 2 := by omega
          have c2 : 2 * (r + 1 + 1) ≤ 2 * r + 3 + 1 := by omega
          have c3 : 2 * (r + 1) ≤ 2 * r + 3 := by omega
          simp [c1, c2, c3]
          have s1 : 2 * r + 3 - r = (r + 1 + 1) + 1 := by omega
          have s3 : 2 * r + 2 - r = (r + 1) + 1 := by omega
          rw [s1, s3, Nat.add_sub_cancel, Nat.add_sub_cancel,
              hbin1 (r + 1 + 1), hbin1 (r + 1),
              binom_self (r + 1 + 1), binom_self (r + 1), hbin1 r]; omega
        · have hk_ge : 2 * r + 4 ≤ k := by omega
          unfold waring
          have c1 : 2 * (r + 1 + 1) ≤ k + 2 := by omega
          have c2 : 2 * (r + 1 + 1) ≤ k + 1 := by omega
          have c3 : 2 * (r + 1) ≤ k := by omega
          simp [c1, c2, c3]
          obtain ⟨N, hN⟩ : ∃ N, k - (r + 1) = N + 1 := ⟨k - (r + 1) - 1, by omega⟩
          have s1 : k - r = (N + 1) + 1 := by omega
          rw [s1, hN, Nat.add_sub_cancel, Nat.add_sub_cancel]
          change (binom (N + 1) (r + 1) + binom (N + 1) (r + 1 + 1)) + (binom N r + binom N (r + 1)) =
              binom (N + 1) (r + 1 + 1) + binom N (r + 1) + (binom (N + 1) (r + 1) + binom N r)
          omega

theorem waring_prime_dvd {p j : Nat} (hp : IsNatPrime p) (hj1 : 1 ≤ j) :
    p ∣ waring p j := by
  by_cases hle : 2 * j ≤ p
  · unfold waring
    have hj0 : ¬(j = 0) := by omega
    simp [hj0, hle]
    obtain ⟨N, hN⟩ : ∃ N, p - j = N + 1 := ⟨p - j - 1, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
    have hp_eq : p = N + r + 2 := by omega
    rw [hN, Nat.add_sub_cancel, Nat.add_sub_cancel]
    have hid : (N + 1) * (binom (N + 1) (r + 1) + binom N r) =
        p * binom (N + 1) (r + 1) := by
      have hsb := (succ_mul_binom N r).symm
      rw [Nat.left_distrib, hsb, hp_eq]; grind
    have hcop : Nat.Coprime p (N + 1) := by
      unfold Nat.Coprime
      rcases hp.2 (Nat.gcd p (N + 1)) (Nat.gcd_dvd_left p (N + 1)) with h1 | hpeq
      · exact h1
      · exfalso
        have hd := Nat.gcd_dvd_right p (N + 1)
        rw [hpeq] at hd
        have := Nat.le_of_dvd (by omega) hd
        omega
    exact nat_coprime_dvd_of_dvd_mul hcop ⟨binom (N + 1) (r + 1), hid⟩
  · rw [waring_gt_half hj1 (by omega)]; exact ⟨0, (Nat.mul_zero p).symm⟩

def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumInt m f + f m

@[simp] theorem sumInt_zero (f : Nat → Int) : sumInt 0 f = 0 := rfl
@[simp] theorem sumInt_succ (m : Nat) (f : Nat → Int) : sumInt (m + 1) f = sumInt m f + f m := rfl

theorem sumInt_shift_one (m : Nat) (f : Nat → Int) :
    sumInt (m + 1) f = f 0 + sumInt m (fun j => f (j + 1)) := by
  induction m with
  | zero => simp
  | succ k ih => rw [sumInt_succ (k + 1) f, ih, sumInt_succ k]; omega

theorem sumInt_sub (m : Nat) (f g : Nat → Int) :
    sumInt m (fun j => f j - g j) = sumInt m f - sumInt m g := by
  induction m with
  | zero => simp
  | succ k ih => rw [sumInt_succ, sumInt_succ, sumInt_succ, ih]; omega

theorem sumInt_mul_left (c : Int) (m : Nat) (f : Nat → Int) :
    c * sumInt m f = sumInt m (fun j => c * f j) := by
  induction m with
  | zero => simp
  | succ k ih => rw [sumInt_succ, sumInt_succ, Int.mul_add, ih]

theorem sumInt_congr {m : Nat} {f g : Nat → Int}
    (h : ∀ j : Nat, j < m → f j = g j) : sumInt m f = sumInt m g := by
  induction m with
  | zero => rfl
  | succ k ih => rw [sumInt_succ, sumInt_succ, ih (fun j hj => h j (by omega)), h k (by omega)]

theorem int_dvd_sumInt {d : Int} (m : Nat) (f : Nat → Int)
    (h : ∀ j : Nat, j < m → d ∣ f j) : d ∣ sumInt m f := by
  induction m with
  | zero => exact ⟨0, (Int.mul_zero d).symm⟩
  | succ k ih =>
    rw [sumInt_succ]
    rcases ih (fun j hj => h j (by omega)) with ⟨a, ha⟩
    rcases h k (by omega) with ⟨b, hb⟩
    exact ⟨a + b, by rw [ha, hb, Int.mul_add]⟩

theorem lucasP_one_waring (n : Int) :
    ∀ k : Nat, lucasP 1 n k =
      sumInt (k + 1) (fun j => ((-1 : Int) ^ j) * Int.ofNat (waring k j) * (n ^ j))
  | 0 => by simp [lucasP, waring]
  | 1 => by simp [lucasP, waring]
  | k + 2 => by
    have ih1 := lucasP_one_waring n k
    have ih2 := lucasP_one_waring n (k + 1)
    change 1 * lucasP 1 n (k + 1) - n * lucasP 1 n k = _
    rw [Int.one_mul, ih2, ih1]
    have hpad1 : sumInt (k + 2) (fun j => ((-1 : Int) ^ j) * Int.ofNat (waring (k + 1) j) * (n ^ j)) =
        sumInt (k + 3) (fun j => ((-1 : Int) ^ j) * Int.ofNat (waring (k + 1) j) * (n ^ j)) := by
      rw [sumInt_succ (k + 2)]
      have hw0 : waring (k + 1) (k + 2) = 0 := waring_gt_half (by omega) (by omega)
      rw [hw0]; simp
    have hpad2 : sumInt (k + 1) (fun j => ((-1 : Int) ^ j) * Int.ofNat (waring k j) * (n ^ j)) =
        sumInt (k + 2) (fun j => ((-1 : Int) ^ j) * Int.ofNat (waring k j) * (n ^ j)) := by
      rw [sumInt_succ (k + 1)]
      have hw0 : waring k (k + 1) = 0 := waring_gt_half (by omega) (by omega)
      rw [hw0]; simp
    rw [hpad1, hpad2, sumInt_shift_one (k + 2), sumInt_shift_one (k + 2), sumInt_mul_left n (k + 2)]
    have hf0 : ((-1 : Int) ^ (0 : Nat)) * Int.ofNat (waring (k + 1) 0) * (n ^ (0 : Nat)) =
        ((-1 : Int) ^ (0 : Nat)) * Int.ofNat (waring (k + 2) 0) * (n ^ (0 : Nat)) := by
      simp [waring]
    have hmid : sumInt (k + 2) (fun j =>
          ((-1 : Int) ^ (j + 1)) * Int.ofNat (waring (k + 1) (j + 1)) * (n ^ (j + 1)) -
          n * (((-1 : Int) ^ j) * Int.ofNat (waring k j) * (n ^ j))) =
        sumInt (k + 2) (fun j =>
          ((-1 : Int) ^ (j + 1)) * Int.ofNat (waring (k + 2) (j + 1)) * (n ^ (j + 1))) := by
      apply sumInt_congr
      intro j _
      rw [waring_rec k j, Int.pow_succ (-1) j, Int.pow_succ n j]
      have hcast : Int.ofNat (waring (k + 1) (j + 1) + waring k j) =
          Int.ofNat (waring (k + 1) (j + 1)) + Int.ofNat (waring k j) := rfl
      rw [hcast]; grind
    rw [← hmid, sumInt_sub (k + 2), hf0]; omega

theorem lucasP_one_prime_ne_one {p : Nat} {n : Int}
    (hp : IsNatPrime p) (hp3 : 3 ≤ p) (hn2 : 2 ≤ n) : lucasP 1 n p ≠ 1 := by
  intro heq
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  have hw := lucasP_one_waring n (q + 2)
  rw [heq, sumInt_shift_one (q + 2), sumInt_shift_one (q + 1)] at hw
  have ht0 : ((-1 : Int) ^ (0 : Nat)) * Int.ofNat (waring (q + 2) 0) * (n ^ (0 : Nat)) = 1 := by
    simp [waring]
  have ht1 : ((-1 : Int) ^ (1 : Nat)) * Int.ofNat (waring (q + 2) 1) * (n ^ (1 : Nat)) =
      -(Int.ofNat (q + 2) * n) := by
    have hw1 : waring (q + 2) 1 = q + 2 := by
      unfold waring
      have hc : 2 * 1 ≤ q + 2 := by omega
      simp [hc, binom_one_right]
    rw [hw1]; simp [Int.pow_succ]; grind
  have hdvd : (Int.ofNat (q + 2) * (n * n)) ∣
      sumInt (q + 1) (fun i =>
        ((-1 : Int) ^ (i + 2)) * Int.ofNat (waring (q + 2) (i + 2)) * (n ^ (i + 2))) := by
    apply int_dvd_sumInt
    intro i _
    obtain ⟨w, hw_eq⟩ := waring_prime_dvd hp (j := i + 2) (by omega)
    have hcast : Int.ofNat (waring (q + 2) (i + 2)) = Int.ofNat (q + 2) * Int.ofNat w := by
      rw [hw_eq]; rfl
    have hpow : n ^ (i + 2) = (n * n) * (n ^ i) := by
      rw [Int.pow_succ, Int.pow_succ]; grind
    rw [hcast, hpow]
    exact ⟨((-1 : Int) ^ (i + 2)) * Int.ofNat w * (n ^ i), by grind⟩
  rcases hdvd with ⟨R, hR⟩
  change 1 = ((-1 : Int) ^ (0 : Nat)) * Int.ofNat (waring (q + 2) 0) * (n ^ (0 : Nat)) +
      (((-1 : Int) ^ (1 : Nat)) * Int.ofNat (waring (q + 2) 1) * (n ^ (1 : Nat)) +
       sumInt (q + 1) (fun i =>
         ((-1 : Int) ^ (i + 2)) * Int.ofNat (waring (q + 2) (i + 2)) * (n ^ (i + 2)))) at hw
  rw [ht0, ht1, hR] at hw
  have hfac : (Int.ofNat (q + 2) * n) * (n * R - 1) = 0 := by grind
  have hq2_pos : 0 < Int.ofNat (q + 2) := by change (0 : Int) < ((q + 2 : Nat) : Int); omega
  have hpn_pos : 0 < Int.ofNat (q + 2) * n := Int.mul_pos hq2_pos (by omega)
  rcases Int.mul_eq_zero.mp hfac with hbad | hnR
  · omega
  · by_cases hR1 : 1 ≤ R
    · have := Int.mul_le_mul hn2 hR1 (by decide) (by omega); omega
    · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ n) (by omega : R ≤ 0); omega

/-- **Theorem 1.4 (Unconditional)**: Equal odd exponents `ε α^(2r+1) + δ β^(2r+1) ≠ 1` across all 3 rings. -/
theorem thm4_no_equal_odd_signed_catalan {t c : Int} (hP : IsThreeRingParam t c)
    {r : Nat} {ε δ : Int} {α β : QInt t c}
    (hr : 1 ≤ r) (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (2 * r + 1)) + ofInt δ * (β ^ (2 * r + 1)) ≠ 1 := by
  intro heq
  obtain ⟨p, m, hp, hp3, hp_odd, _hm1, hpm⟩ := exists_odd_prime_factor hr
  obtain ⟨K, hK_eq⟩ : ∃ K, p = 2 * K + 1 := ⟨p / 2, by omega⟩
  have hK1 : 1 ≤ K := by omega
  have hsign_pow : ∀ {s : Int} (hs : IsSign s) (z : QInt t c),
      (ofInt s * z) ^ p = ofInt s * (z ^ p) := by
    intro s hs z
    rcases hs with rfl | rfl
    · change (1 * z) ^ p = 1 * (z ^ p); rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, hK_eq, neg_pow_odd]
  have hnegδ : IsSign (-δ) := by
    rcases hδ with rfl | rfl
    · exact .inr rfl
    · exact .inl rfl
  let αm := α ^ m
  let βm := β ^ m
  have hαm_nz : αm ≠ 0 := pow_ne_zero hP hα m
  have hβm_nz : βm ≠ 0 := pow_ne_zero hP hβ m
  let γ2 := ofInt ε * αm
  let γ1 := ofInt (-δ) * βm
  have hpm_comm : 2 * r + 1 = m * p := by rw [hpm, Nat.mul_comm]
  have hdiff : γ2 ^ p - γ1 ^ p = 1 := by
    dsimp [γ2, γ1, αm, βm]
    rw [hsign_pow hε (α ^ m), hsign_pow hnegδ (β ^ m), ← pow_mul, ← pow_mul, ← hpm_comm]
    apply QInt.ext
    · have := congrArg QInt.re heq; simp at this ⊢; grind
    · have := congrArg QInt.im heq; simp at this ⊢; grind
  let y := γ1 ^ p
  have hx_eq : γ2 ^ p = y + 1 := by
    apply QInt.ext
    · have := congrArg QInt.re hdiff; simp [y] at this ⊢; omega
    · have := congrArg QInt.im hdiff; simp [y] at this ⊢; omega
  have hn1_ge1 : 1 ≤ norm γ1 := by
    have : norm γ1 = norm βm := by
      dsimp [γ1]; rw [norm_mul, norm_ofInt]; rcases hδ with rfl | rfl <;> simp
    rw [this]; exact norm_pos hP hβm_nz
  have hn2_ge1 : 1 ≤ norm γ2 := by
    have : norm γ2 = norm αm := by
      dsimp [γ2]; rw [norm_mul, norm_ofInt]; rcases hε with rfl | rfl <;> simp
    rw [this]; exact norm_pos hP hαm_nz
  have hD := disc_bounds_of_param hP
  have hcs_id := norm_succ_diff_sq_id y
  have hD_im_nn : 0 ≤ (4 * c - t * t) * (y.im * y.im) :=
    Int.mul_nonneg (by omega) (int_sq_nonneg y.im)
  have hcs_le : (norm (γ2 ^ p) - norm y) * (norm (γ2 ^ p) - norm y) <
      2 * (norm (γ2 ^ p) + norm y) := by
    rw [hx_eq]; omega
  by_cases hne : norm γ2 ≠ norm γ1
  · rw [norm_pow, norm_pow] at hcs_le
    by_cases hlt : norm γ1 < norm γ2
    · have := pow_gap_gt_two_sum hn1_ge1 hlt hp3; omega
    · have hgt := pow_gap_gt_two_sum hn2_ge1 (by omega : norm γ2 < norm γ1) hp3
      have hsym : ((norm γ1) ^ p - (norm γ2) ^ p) * ((norm γ1) ^ p - (norm γ2) ^ p) =
          ((norm γ2) ^ p - (norm γ1) ^ p) * ((norm γ2) ^ p - (norm γ1) ^ p) := by grind
      omega
  · have hn_eq : norm γ2 = norm γ1 := by omega
    have hny_eq : norm (y + 1) = norm y := by
      rw [← hx_eq]; dsimp [y]; rw [norm_pow, norm_pow, hn_eq]
    have htr_y : trace y = -1 := by
      have := norm_succ_sub_norm y; omega
    rcases hP with ⟨rfl, rfl⟩ | hP_odd
    · unfold trace at htr_y; omega
    · have ht1 : t = 1 ∧ (c = 2 ∨ c = 3) := by
        rcases hP_odd with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1, .inl h2⟩
        · exact ⟨h1, .inr h2⟩
      let s := trace γ1
      let n := norm γ1
      have hluc : lucasP s n p = -1 := by
        dsimp [s, n]; rw [← trace_pow_eq_lucasP γ1 p]; exact htr_y
      have hs_dvd : s ∣ (-1 : Int) := by
        rw [← hluc, hK_eq]; exact trace_dvd_lucasP_odd s n K
      have hs_pm1 : s = 1 ∨ s = -1 := by
        rcases hs_dvd with ⟨q, hq⟩
        have hq_nz : q ≠ 0 := fun h0 => by rw [h0] at hq; omega
        have hq2 : 1 ≤ q * q := int_nz_sq_ge_one hq_nz
        have hs2_le1 : s * s ≤ 1 := by
          have h1 : (s * q) * (s * q) = 1 := by rw [← hq]; rfl
          have := Int.mul_le_mul_of_nonneg_left hq2 (int_sq_nonneg s)
          have hrew : (s * s) * (q * q) = (s * q) * (s * q) := by grind
          omega
        by_cases hge2 : 2 ≤ s
        · have := int_sq_ge_of_ge (by decide) hge2; omega
        · by_cases hle2 : s ≤ -2
          · have := int_sq_ge_of_le_neg (a := 2) (by decide) hle2; omega
          · have hc : s = -1 ∨ s = 0 ∨ s = 1 := by omega
            rcases hc with h | h | h
            · exact .inr h
            · rw [h] at hq; omega
            · exact .inl h
      have hn_ge2 : 2 ≤ n := by
        have h4 := four_mul_norm γ1
        change 4 * n = s * s + (4 * c - t * t) * (γ1.im * γ1.im) at h4
        have hs2_1 : s * s = 1 := by rcases hs_pm1 with h | h <;> rw [h] <;> rfl
        rw [hs2_1] at h4
        have him_nz : γ1.im ≠ 0 := fun h0 => by rw [h0] at h4; omega
        have := int_nz_sq_ge_one him_nz
        have := Int.mul_le_mul (by omega : 7 ≤ 4 * c - t * t) this (by decide) (by omega)
        omega
      rcases hs_pm1 with hs1 | hsm1
      · rw [hs1] at hluc
        have hmodn := lucasP_one_mod_n n p (by omega)
        rw [hluc] at hmodn
        rcases hmodn with ⟨q, hq⟩
        have hq_neg : q ≤ -1 := by
          by_cases hq0 : 0 ≤ q
          · have := Int.mul_nonneg (by omega : 0 ≤ n) hq0; omega
          · omega
        have hn_le2 : n ≤ 2 := by
          by_contra hgt2
          have := Int.mul_le_mul (by omega : 3 ≤ n) (by omega : 1 ≤ -q) (by decide) (by omega)
          have hnq : n * (-q) = -(n * q) := by grind
          omega
        have hn_eq2 : n = 2 := by omega
        rw [hn_eq2, hK_eq] at hluc
        have hmod8 := (lucasP_one_two_mod8 K hK1).1
        rw [hluc] at hmod8
        omega
      · rw [hsm1, hK_eq] at hluc
        have hpar := (lucasP_neg_one_parity n K).2
        have hluc1 : lucasP 1 n p = 1 := by rw [hK_eq]; omega
        exact lucasP_one_prime_ne_one hp hp3 hn_ge2 hluc1

end EuclideanCatalan
