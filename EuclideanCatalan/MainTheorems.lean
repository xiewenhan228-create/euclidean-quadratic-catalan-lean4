module

public import EuclideanCatalan.ChordAndTwoThree
public import EuclideanCatalan.PrimeBranches

@[expose] public section

/-!
# `EuclideanCatalan/MainTheorems.lean`

Unconditional forward verification of the 34 listed non-unit pairs and the `ℤ[√-2]`
classical mixed family as verified solutions, together with conditional global completeness
for nonzero bases (`α, β ≠ 0`) and exponents `m, n ≥ 2` under `ThreeRingsResidualSpec` (Theorem 1.9).
-/

namespace EuclideanCatalan

open QInt

def IsClassicalSolSqrt2 (m n : Nat) (α β : ZSqrtNeg2) : Prop :=
  ((∃ k : Nat, 1 ≤ k ∧ m = 2 * k + 1) ∧ n = 2 ∧ α = ⟨-1, 0⟩ ∧ (β = ⟨0, 1⟩ ∨ β = ⟨0, -1⟩)) ∨
  (m = 2 ∧ n = 3 ∧ (α = ⟨3, 0⟩ ∨ α = ⟨-3, 0⟩) ∧ β = ⟨2, 0⟩) ∨
  (m = 2 ∧ n = 5 ∧ (α = ⟨0, 11⟩ ∨ α = ⟨0, -11⟩) ∧ β = ⟨-3, 0⟩) ∨
  (m = 3 ∧ n = 2 ∧ α = ⟨-23, 0⟩ ∧ (β = ⟨0, 78⟩ ∨ β = ⟨0, -78⟩)) ∨
  (m = 3 ∧ n = 2 ∧ ((α = ⟨0, 1⟩ ∧ (β = ⟨1, -1⟩ ∨ β = ⟨-1, 1⟩)) ∨
                    (α = ⟨0, -1⟩ ∧ (β = ⟨1, 1⟩ ∨ β = ⟨-1, -1⟩))))

def IsClassicalSolOmega7 (m n : Nat) (α β : ZOmega7) : Prop :=
  (m = 2 ∧ n = 3 ∧ (α = ⟨3, 0⟩ ∨ α = ⟨-3, 0⟩) ∧ β = ⟨2, 0⟩) ∨
  (m = 2 ∧ n = 3 ∧ (α = ⟨-1, 2⟩ ∨ α = ⟨1, -2⟩) ∧ β = ⟨-2, 0⟩) ∨
  (m = 2 ∧ n = 3 ∧ (α = ⟨-3, 6⟩ ∨ α = ⟨3, -6⟩) ∧ β = ⟨-4, 0⟩) ∨
  (m = 2 ∧ n = 3 ∧ (α = ⟨-39, 78⟩ ∨ α = ⟨39, -78⟩) ∧ β = ⟨-22, 0⟩) ∨
  (m = 2 ∧ n = 3 ∧ (((α = ⟨1, -1⟩ ∨ α = ⟨-1, 1⟩) ∧ β = ⟨0, 1⟩) ∨
                    ((α = ⟨0, 1⟩ ∨ α = ⟨0, -1⟩) ∧ β = ⟨1, -1⟩))) ∨
  (m = 3 ∧ n = 2 ∧ α = ⟨-3, 0⟩ ∧ (β = ⟨-2, 4⟩ ∨ β = ⟨2, -4⟩))

def IsClassicalSolOmega11 (m n : Nat) (α β : ZOmega11) : Prop :=
  (m = 2 ∧ n = 3 ∧ (α = ⟨3, 0⟩ ∨ α = ⟨-3, 0⟩) ∧ β = ⟨2, 0⟩) ∨
  (m = 2 ∧ n = 3 ∧ (α = ⟨13, 8⟩ ∨ α = ⟨-13, -8⟩) ∧ β = ⟨6, 2⟩) ∨
  (m = 2 ∧ n = 3 ∧ (α = ⟨21, -8⟩ ∨ α = ⟨-21, 8⟩) ∧ β = ⟨8, -2⟩) ∨
  (m = 3 ∧ n = 2 ∧ ((α = ⟨1, 1⟩ ∧ (β = ⟨0, 2⟩ ∨ β = ⟨0, -2⟩)) ∨
                    (α = ⟨2, -1⟩ ∧ (β = ⟨2, -2⟩ ∨ β = ⟨-2, 2⟩))))

structure ThreeRingsResidualSpec : Prop where
  residual_sqrt2 :
    ∀ (m n : Nat) (α β : ZSqrtNeg2),
      2 ≤ m → 2 ≤ n → α ≠ 0 → β ≠ 0 → ¬IsUnitQ α → ¬IsUnitQ β →
      ¬(m = n) → ¬(m = 2 ∧ n = 3) → α ^ m - β ^ n = 1 →
      IsClassicalSolSqrt2 m n α β
  residual_omega7 :
    ∀ (m n : Nat) (α β : ZOmega7),
      2 ≤ m → 2 ≤ n → α ≠ 0 → β ≠ 0 → ¬(m = n) →
      ¬(m = 2 ∧ n = 3 ∧ β.im ≠ 0) → ¬(m = 3 ∧ n = 2 ∧ α.im ≠ 0) →
      α ^ m - β ^ n = 1 → IsClassicalSolOmega7 m n α β
  residual_omega11 :
    ∀ (m n : Nat) (α β : ZOmega11),
      2 ≤ m → 2 ≤ n → α ≠ 0 → β ≠ 0 → ¬(m = n) →
      ¬(m = 2 ∧ n = 3) → ¬(m = 3 ∧ n = 2 ∧ α.im ≠ 0) →
      α ^ m - β ^ n = 1 → IsClassicalSolOmega11 m n α β

theorem verify_classical_sqrt2 {m n : Nat} {α β : ZSqrtNeg2}
    (h : IsClassicalSolSqrt2 m n α β) : α ^ m - β ^ n = 1 := by
  rcases h with (⟨⟨k, _hk1, rfl⟩, rfl, rfl, rfl | rfl⟩ |
                 ⟨rfl, rfl, rfl | rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl | rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl, rfl | rfl⟩ |
                 ⟨rfl, rfl, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩⟩)
  · have hm1 : (⟨-1, 0⟩ : ZSqrtNeg2) = -1 := rfl
    rw [hm1, neg_pow_odd 1 k, one_pow]; decide
  · have hm1 : (⟨-1, 0⟩ : ZSqrtNeg2) = -1 := rfl
    rw [hm1, neg_pow_odd 1 k, one_pow]; decide
  all_goals decide

theorem verify_classical_omega7 {m n : Nat} {α β : ZOmega7}
    (h : IsClassicalSolOmega7 m n α β) : α ^ m - β ^ n = 1 := by
  rcases h with (⟨rfl, rfl, rfl | rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl | rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl | rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl | rfl, rfl⟩ |
                 ⟨rfl, rfl, ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩⟩ |
                 ⟨rfl, rfl, rfl, rfl | rfl⟩) <;> decide

theorem verify_classical_omega11 {m n : Nat} {α β : ZOmega11}
    (h : IsClassicalSolOmega11 m n α β) : α ^ m - β ^ n = 1 := by
  rcases h with (⟨rfl, rfl, rfl | rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl | rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl | rfl, rfl⟩ |
                 ⟨rfl, rfl, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩⟩) <;> decide

private theorem no_equal_exponents_classical {t c : Int} (hP : IsThreeRingParam t c)
    {m : Nat} {α β : QInt t c} (hm : 2 ≤ m) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ m - β ^ m ≠ 1 := by
  by_cases hev : m % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    exact (thm3_even_even_and_pell_dichotomy hP).1 (by omega) (by omega) hα hβ
  · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
    intro heq
    apply thm4_no_equal_odd_signed_catalan hP (r := r) (ε := 1) (δ := -1)
      (by omega) (.inl rfl) (.inr rfl) hα hβ
    apply QInt.ext
    · have := congrArg QInt.re heq; simp at this ⊢; omega
    · have := congrArg QInt.im heq; simp at this ⊢; omega

/-- **Theorem 1.9**: Unconditional forward verification of the 34 pairs and mixed family as solutions,
    plus conditional global completeness for `α, β ≠ 0`, `m, n ≥ 2` under `ThreeRingsResidualSpec`. -/
theorem thm9_global_classical_three_rings :
    (∀ {m n : Nat} {α β : ZSqrtNeg2}, IsClassicalSolSqrt2 m n α β → α ^ m - β ^ n = 1) ∧
    (∀ {m n : Nat} {α β : ZOmega7}, IsClassicalSolOmega7 m n α β → α ^ m - β ^ n = 1) ∧
    (∀ {m n : Nat} {α β : ZOmega11}, IsClassicalSolOmega11 m n α β → α ^ m - β ^ n = 1) ∧
    (∀ (_hSpec : ThreeRingsResidualSpec),
      (∀ {m n : Nat} {α β : ZSqrtNeg2}, 2 ≤ m → 2 ≤ n → α ≠ 0 → β ≠ 0 →
        (α ^ m - β ^ n = 1 ↔ IsClassicalSolSqrt2 m n α β)) ∧
      (∀ {m n : Nat} {α β : ZOmega7}, 2 ≤ m → 2 ≤ n → α ≠ 0 → β ≠ 0 →
        (α ^ m - β ^ n = 1 ↔ IsClassicalSolOmega7 m n α β)) ∧
      (∀ {m n : Nat} {α β : ZOmega11}, 2 ≤ m → 2 ≤ n → α ≠ 0 → β ≠ 0 →
        (α ^ m - β ^ n = 1 ↔ IsClassicalSolOmega11 m n α β))) := by
  refine ⟨fun h => verify_classical_sqrt2 h,
          fun h => verify_classical_omega7 h,
          fun h => verify_classical_omega11 h, ?_⟩
  intro hSpec
  refine ⟨?_, ?_, ?_⟩
  · -- Ring 1: ZSqrtNeg2
    intro m n α β hm hn hα hβ
    constructor
    · intro heq
      by_cases hu : IsUnitQ α ∨ IsUnitQ β
      · exact .inl ((thm2_unit_and_mixed_trichotomy.1 hm hn hα hβ).mp ⟨heq, hu⟩)
      · have hnuα : ¬IsUnitQ α := fun h => hu (.inl h)
        have hnuβ : ¬IsUnitQ β := fun h => hu (.inr h)
        by_cases hmn : m = n
        · subst hmn; exact absurd heq (no_equal_exponents_classical param_sqrt2 hm hα hβ)
        · by_cases h23 : m = 2 ∧ n = 3
          · rcases h23 with ⟨rfl, rfl⟩
            have ⟨hα3, hβ2⟩ := (thm6_classical_2_3_sqrt2_and_omega11.1 hα hβ).mp heq
            exact .inr (.inl ⟨rfl, rfl, hα3, hβ2⟩)
          · exact hSpec.residual_sqrt2 m n α β hm hn hα hβ hnuα hnuβ hmn h23 heq
    · exact verify_classical_sqrt2
  · -- Ring 2: ZOmega7
    intro m n α β hm hn hα hβ
    constructor
    · intro heq
      by_cases hmn : m = n
      · subst hmn; exact absurd heq (no_equal_exponents_classical param_omega7 hm hα hβ)
      · by_cases h23 : m = 2 ∧ n = 3 ∧ β.im ≠ 0
        · rcases h23 with ⟨rfl, rfl, hβim⟩
          have hsigned : ofInt 1 * (α ^ (2 : Nat)) + ofInt (-1) * (β ^ (3 : Nat)) = 1 := by
            apply QInt.ext
            · have := congrArg QInt.re heq; simp at this ⊢; omega
            · have := congrArg QInt.im heq; simp at this ⊢; omega
          have hnr := (thm5_nonreal_cube_2_3_all_three.2.1 (.inl rfl) (.inr rfl) hα hβim).mp hsigned
          rcases hnr with ⟨_, ⟨hβ1, hα1⟩ | ⟨hβ2, hα2⟩⟩
          · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, .inl ⟨hα1, by rw [hβ1]; rfl⟩⟩))))
          · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, .inr ⟨hα2, by rw [hβ2]; rfl⟩⟩))))
        · by_cases h32 : m = 3 ∧ n = 2 ∧ α.im ≠ 0
          · exfalso
            rcases h32 with ⟨rfl, rfl, hαim⟩
            have hsigned : ofInt (-1) * (β ^ (2 : Nat)) + ofInt 1 * (α ^ (3 : Nat)) = 1 := by
              apply QInt.ext
              · have := congrArg QInt.re heq; simp at this ⊢; omega
              · have := congrArg QInt.im heq; simp at this ⊢; omega
            have hnr := (thm5_nonreal_cube_2_3_all_three.2.1 (.inr rfl) (.inl rfl) hβ hαim).mp hsigned
            exact absurd hnr.1 (by decide)
          · exact hSpec.residual_omega7 m n α β hm hn hα hβ hmn h23 h32 heq
    · exact verify_classical_omega7
  · -- Ring 3: ZOmega11
    intro m n α β hm hn hα hβ
    constructor
    · intro heq
      by_cases hmn : m = n
      · subst hmn; exact absurd heq (no_equal_exponents_classical param_omega11 hm hα hβ)
      · by_cases h23 : m = 2 ∧ n = 3
        · rcases h23 with ⟨rfl, rfl⟩
          rcases (thm6_classical_2_3_sqrt2_and_omega11.2 hα hβ).mp heq with
            ⟨hα1, hβ1⟩ | ⟨hα2, hβ2⟩ | ⟨hα3, hβ3⟩
          · exact .inl ⟨rfl, rfl, hα1, hβ1⟩
          · exact .inr (.inl ⟨rfl, rfl, hα2, hβ2⟩)
          · exact .inr (.inr (.inl ⟨rfl, rfl, hα3, hβ3⟩))
        · by_cases h32 : m = 3 ∧ n = 2 ∧ α.im ≠ 0
          · rcases h32 with ⟨rfl, rfl, hαim⟩
            have hsigned : ofInt (-1) * (β ^ (2 : Nat)) + ofInt 1 * (α ^ (3 : Nat)) = 1 := by
              apply QInt.ext
              · have := congrArg QInt.re heq; simp at this ⊢; omega
              · have := congrArg QInt.im heq; simp at this ⊢; omega
            have hnr := (thm5_nonreal_cube_2_3_all_three.2.2 (.inr rfl) (.inl rfl) hβ hαim).mp hsigned
            rcases hnr with ⟨hbad, _⟩ | ⟨_, ⟨hα1, hβ1⟩ | ⟨hα2, hβ2⟩⟩
            · exact absurd hbad (by decide)
            · exact .inr (.inr (.inr ⟨rfl, rfl, .inl ⟨hα1, hβ1⟩⟩))
            · exact .inr (.inr (.inr ⟨rfl, rfl, .inr ⟨by rw [hα2]; rfl, hβ2⟩⟩))
          · exact hSpec.residual_omega11 m n α β hm hn hα hβ hmn h23 h32 heq
    · exact verify_classical_omega11

end EuclideanCatalan