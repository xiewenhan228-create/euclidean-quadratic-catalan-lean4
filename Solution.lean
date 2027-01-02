module

public import EuclideanCatalan

@[expose] public section

/-!
# `Solution.lean`

Standalone Comparator / Palomar solution module discharging all 9 theorems of `Challenge.lean`
inside `namespace EuclideanCatalanChallenge` without importing `Challenge`.
-/

namespace EuclideanCatalanChallenge

/-- Quadratic integer `re + im * θ` over `ℤ[θ] / (θ² - t θ + c)`. -/
structure QInt (t c : Int) where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace QInt

def ofInt {t c : Int} (n : Int) : QInt t c := ⟨n, 0⟩

instance {t c : Int} : OfNat (QInt t c) n := ⟨⟨Int.ofNat n, 0⟩⟩

def gen {t c : Int} : QInt t c := ⟨0, 1⟩

def add {t c : Int} (x y : QInt t c) : QInt t c := ⟨x.re + y.re, x.im + y.im⟩
def neg {t c : Int} (x : QInt t c) : QInt t c := ⟨-x.re, -x.im⟩
def sub {t c : Int} (x y : QInt t c) : QInt t c := ⟨x.re - y.re, x.im - y.im⟩
def mul {t c : Int} (x y : QInt t c) : QInt t c :=
  ⟨x.re * y.re - c * x.im * y.im, x.re * y.im + x.im * y.re + t * x.im * y.im⟩

def conj {t c : Int} (x : QInt t c) : QInt t c := ⟨x.re + t * x.im, -x.im⟩
def trace {t c : Int} (x : QInt t c) : Int := 2 * x.re + t * x.im
def norm {t c : Int} (x : QInt t c) : Int := x.re * x.re + t * x.re * x.im + c * x.im * x.im

def qpow {t c : Int} (x : QInt t c) : Nat → QInt t c
  | 0 => 1
  | k + 1 => mul (qpow x k) x

instance {t c : Int} : Add (QInt t c) := ⟨add⟩
instance {t c : Int} : Neg (QInt t c) := ⟨neg⟩
instance {t c : Int} : Sub (QInt t c) := ⟨sub⟩
instance {t c : Int} : Mul (QInt t c) := ⟨mul⟩
instance {t c : Int} : Pow (QInt t c) Nat := ⟨qpow⟩

def DvdQ {t c : Int} (a b : QInt t c) : Prop := ∃ k : QInt t c, b = a * k
def IsUnitQ {t c : Int} (u : QInt t c) : Prop := ∃ v : QInt t c, u * v = 1
def IsCoprimeQ {t c : Int} (a b : QInt t c) : Prop := ∃ u v : QInt t c, u * a + v * b = 1

end QInt

open QInt

abbrev ZSqrtNeg2 := QInt 0 2
abbrev ZOmega7   := QInt 1 2
abbrev ZOmega11  := QInt 1 3

def IsThreeRingParam (t c : Int) : Prop :=
  (t = 0 ∧ c = 2) ∨ (t = 1 ∧ c = 2) ∨ (t = 1 ∧ c = 3)

def IsNatPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
def IsSign (s : Int) : Prop := s = 1 ∨ s = -1

/-- Non-real-cube `(2, 3)` solutions (`β.im ≠ 0`) to `ε α² + δ β³ = 1` across the three rings. -/
def IsNonReal23Sqrt2 (ε δ : Int) (α β : ZSqrtNeg2) : Prop :=
  ε = -1 ∧ ((β = ⟨0, δ⟩ ∧ (α = ⟨1, -1⟩ ∨ α = ⟨-1, 1⟩)) ∨
            (β = ⟨0, -δ⟩ ∧ (α = ⟨1, 1⟩ ∨ α = ⟨-1, -1⟩)))

def IsNonReal23Omega7 (ε δ : Int) (α β : ZOmega7) : Prop :=
  ε = 1 ∧ ((β = ⟨0, -δ⟩ ∧ (α = ⟨1, -1⟩ ∨ α = ⟨-1, 1⟩)) ∨
           (β = ⟨-δ, δ⟩ ∧ (α = ⟨0, 1⟩ ∨ α = ⟨0, -1⟩)))

def IsNonReal23Omega11 (ε δ : Int) (α β : ZOmega11) : Prop :=
  (ε = 1 ∧ ((β = ⟨-6 * δ, -2 * δ⟩ ∧ (α = ⟨13, 8⟩ ∨ α = ⟨-13, -8⟩)) ∨
            (β = ⟨-8 * δ, 2 * δ⟩ ∧ (α = ⟨21, -8⟩ ∨ α = ⟨-21, 8⟩)))) ∨
  (ε = -1 ∧ ((β = ⟨δ, δ⟩ ∧ (α = ⟨0, 2⟩ ∨ α = ⟨0, -2⟩)) ∨
             (β = ⟨2 * δ, -δ⟩ ∧ (α = ⟨2, -2⟩ ∨ α = ⟨-2, 2⟩))))

/-- Cataloged verified classical Catalan solution predicates (`α^m - β^n = 1`, `m, n ≥ 2`, `α, β ≠ 0`;
    global exhaustiveness requires `ChThreeRingsResidualSpec`). -/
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

/-- Explicit residual interface isolating the remaining higher-exponent and low-exponent real-base
    rank-1 twist regimes (including `(2, 3)` with `β.im = 0` in `ℤ[ω₇]`) required for global completeness. -/
structure ChThreeRingsResidualSpec : Prop where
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

/-! ### Exact Bijection Between `EuclideanCatalanChallenge.QInt` and `EuclideanCatalan.QInt` -/

private def toEC {t c : Int} (x : QInt t c) : EuclideanCatalan.QInt t c := ⟨x.re, x.im⟩
private def ofEC {t c : Int} (x : EuclideanCatalan.QInt t c) : QInt t c := ⟨x.re, x.im⟩

private theorem ofEC_toEC {t c : Int} (x : QInt t c) : ofEC (toEC x) = x := by cases x; rfl
private theorem toEC_ofEC {t c : Int} (x : EuclideanCatalan.QInt t c) : toEC (ofEC x) = x := by cases x; rfl
private theorem toEC_inj {t c : Int} {x y : QInt t c} (h : toEC x = toEC y) : x = y := by
  have := congrArg ofEC h; rwa [ofEC_toEC, ofEC_toEC] at this

private theorem toEC_add {t c : Int} (x y : QInt t c) : toEC (x + y) = toEC x + toEC y := rfl
private theorem toEC_sub {t c : Int} (x y : QInt t c) : toEC (x - y) = toEC x - toEC y := rfl
private theorem toEC_neg {t c : Int} (x : QInt t c) : toEC (-x) = -toEC x := rfl
private theorem toEC_mul {t c : Int} (x y : QInt t c) : toEC (x * y) = toEC x * toEC y := rfl
private theorem toEC_ofInt {t c : Int} (n : Int) : toEC (ofInt n : QInt t c) = EuclideanCatalan.QInt.ofInt n := rfl
private theorem toEC_zero {t c : Int} : toEC (0 : QInt t c) = 0 := rfl
private theorem toEC_one {t c : Int} : toEC (1 : QInt t c) = 1 := rfl
private theorem toEC_norm {t c : Int} (x : QInt t c) : norm x = EuclideanCatalan.QInt.norm (toEC x) := rfl

private theorem toEC_pow {t c : Int} (x : QInt t c) : ∀ k : Nat, toEC (x ^ k) = (toEC x) ^ k
  | 0 => rfl
  | k + 1 => by change toEC ((x ^ k) * x) = ((toEC x) ^ k) * toEC x; rw [toEC_mul, toEC_pow x k]

private theorem isUnitQ_iff_ec {t c : Int} (u : QInt t c) :
    IsUnitQ u ↔ EuclideanCatalan.QInt.IsUnitQ (toEC u) := by
  constructor
  · rintro ⟨v, huv⟩; exact ⟨toEC v, by rw [← toEC_mul, huv]; rfl⟩
  · rintro ⟨v, huv⟩; exact ⟨ofEC v, toEC_inj (by rw [toEC_mul, toEC_ofEC, huv]; rfl)⟩

private theorem isCoprimeQ_iff_ec {t c : Int} (a b : QInt t c) :
    IsCoprimeQ a b ↔ EuclideanCatalan.QInt.IsCoprimeQ (toEC a) (toEC b) := by
  constructor
  · rintro ⟨u, v, huv⟩; exact ⟨toEC u, toEC v, by rw [← toEC_mul, ← toEC_mul, ← toEC_add, huv]; rfl⟩
  · rintro ⟨u, v, huv⟩
    exact ⟨ofEC u, ofEC v, toEC_inj (by rw [toEC_add, toEC_mul, toEC_mul, toEC_ofEC, toEC_ofEC, huv]; rfl)⟩

@[simp] private theorem toEC_eq_mk_iff {t c a b : Int} (x : QInt t c) :
    toEC x = ⟨a, b⟩ ↔ x = ⟨a, b⟩ := by
  cases x; simp [toEC]

@[simp] private theorem toEC_eq_one_iff {t c : Int} (x : QInt t c) :
    toEC x = 1 ↔ x = 1 := by
  cases x; change (⟨_, _⟩ : EuclideanCatalan.QInt t c) = ⟨1, 0⟩ ↔ (⟨_, _⟩ : QInt t c) = ⟨1, 0⟩; simp

@[simp] private theorem toEC_eq_neg_one_iff {t c : Int} (x : QInt t c) :
    toEC x = -1 ↔ x = -1 := by
  cases x; change (⟨_, _⟩ : EuclideanCatalan.QInt t c) = ⟨-1, 0⟩ ↔ (⟨_, _⟩ : QInt t c) = ⟨-1, 0⟩; simp

private theorem nonReal23Sqrt2_iff_ec (ε δ : Int) (α β : ZSqrtNeg2) :
    IsNonReal23Sqrt2 ε δ α β ↔ EuclideanCatalan.IsNonReal23Sqrt2 ε δ (toEC α) (toEC β) := by
  simp [IsNonReal23Sqrt2, EuclideanCatalan.IsNonReal23Sqrt2]

private theorem nonReal23Omega7_iff_ec (ε δ : Int) (α β : ZOmega7) :
    IsNonReal23Omega7 ε δ α β ↔ EuclideanCatalan.IsNonReal23Omega7 ε δ (toEC α) (toEC β) := by
  simp [IsNonReal23Omega7, EuclideanCatalan.IsNonReal23Omega7]

private theorem nonReal23Omega11_iff_ec (ε δ : Int) (α β : ZOmega11) :
    IsNonReal23Omega11 ε δ α β ↔ EuclideanCatalan.IsNonReal23Omega11 ε δ (toEC α) (toEC β) := by
  simp [IsNonReal23Omega11, EuclideanCatalan.IsNonReal23Omega11]

private theorem classicalSolSqrt2_iff_ec (m n : Nat) (α β : ZSqrtNeg2) :
    IsClassicalSolSqrt2 m n α β ↔ EuclideanCatalan.IsClassicalSolSqrt2 m n (toEC α) (toEC β) := by
  simp [IsClassicalSolSqrt2, EuclideanCatalan.IsClassicalSolSqrt2]

private theorem classicalSolOmega7_iff_ec (m n : Nat) (α β : ZOmega7) :
    IsClassicalSolOmega7 m n α β ↔ EuclideanCatalan.IsClassicalSolOmega7 m n (toEC α) (toEC β) := by
  simp [IsClassicalSolOmega7, EuclideanCatalan.IsClassicalSolOmega7]

private theorem classicalSolOmega11_iff_ec (m n : Nat) (α β : ZOmega11) :
    IsClassicalSolOmega11 m n α β ↔ EuclideanCatalan.IsClassicalSolOmega11 m n (toEC α) (toEC β) := by
  simp [IsClassicalSolOmega11, EuclideanCatalan.IsClassicalSolOmega11]

theorem chal_thm1_norm_euclidean_and_units {t c : Int} (hP : IsThreeRingParam t c) :
    (∀ x y : QInt t c, norm (x * y) = norm x * norm y) ∧
    (∀ u : QInt t c, IsUnitQ u ↔ (u = 1 ∨ u = -1)) ∧
    (∀ α β : QInt t c, β ≠ 0 → ∃ κ ρ : QInt t c, α = β * κ + ρ ∧ 0 ≤ norm ρ ∧ norm ρ < norm β) := by
  have ⟨h1, h2, h3⟩ := EuclideanCatalan.thm1_norm_euclidean_and_units hP
  refine ⟨fun x y => h1 (toEC x) (toEC y), ?_, ?_⟩
  · intro u
    rw [isUnitQ_iff_ec, h2 (toEC u)]
    constructor
    · rintro (hp | hm)
      · exact .inl (toEC_inj hp)
      · exact .inr (toEC_inj hm)
    · rintro (rfl | rfl)
      · exact .inl rfl
      · exact .inr rfl
  · intro α β hβ
    have hβ' : toEC β ≠ 0 := fun h0 => hβ (toEC_inj h0)
    obtain ⟨κ, ρ, hdiv, hnn, hlt⟩ := h3 (toEC α) (toEC β) hβ'
    refine ⟨ofEC κ, ofEC ρ, toEC_inj ?_, ?_, ?_⟩
    · rw [toEC_add, toEC_mul, toEC_ofEC, toEC_ofEC]; exact hdiv
    · rw [toEC_norm, toEC_ofEC]; exact hnn
    · rw [toEC_norm, toEC_norm, toEC_ofEC]; exact hlt

theorem chal_thm2_unit_and_mixed_trichotomy :
    (∀ {m n : Nat} {α β : ZSqrtNeg2}, 2 ≤ m → 2 ≤ n → α ≠ 0 → β ≠ 0 →
      ((α ^ m - β ^ n = 1 ∧ (IsUnitQ α ∨ IsUnitQ β)) ↔
       ((∃ k : Nat, 1 ≤ k ∧ m = 2 * k + 1) ∧ n = 2 ∧ α = ⟨-1, 0⟩ ∧ (β = ⟨0, 1⟩ ∨ β = ⟨0, -1⟩)))) ∧
    (∀ {m n : Nat} {ε δ : Int} {α β : ZOmega7}, 2 ≤ m → 2 ≤ n → IsSign ε → IsSign δ →
      α ≠ 0 → β ≠ 0 → ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1 →
      ¬IsUnitQ α ∧ ¬IsUnitQ β ∧ 2 ≤ norm α ∧ 2 ≤ norm β) ∧
    (∀ {m n : Nat} {ε δ : Int} {α β : ZOmega11}, 2 ≤ m → 2 ≤ n → IsSign ε → IsSign δ →
      α ≠ 0 → β ≠ 0 → ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1 →
      ¬IsUnitQ α ∧ ¬IsUnitQ β ∧ 3 ≤ norm α ∧ 3 ≤ norm β) := by
  have ⟨h1, h2, h3⟩ := EuclideanCatalan.thm2_unit_and_mixed_trichotomy
  refine ⟨?_, ?_, ?_⟩
  · intro m n α β hm hn hα hβ
    have hα' : toEC α ≠ 0 := fun h0 => hα (toEC_inj h0)
    have hβ' : toEC β ≠ 0 := fun h0 => hβ (toEC_inj h0)
    have hec := h1 hm hn hα' hβ'
    have hlhs : (α ^ m - β ^ n = 1 ∧ (IsUnitQ α ∨ IsUnitQ β)) ↔
        ((toEC α) ^ m - (toEC β) ^ n = 1 ∧
         (EuclideanCatalan.QInt.IsUnitQ (toEC α) ∨ EuclideanCatalan.QInt.IsUnitQ (toEC β))) := by
      rw [isUnitQ_iff_ec, isUnitQ_iff_ec]
      constructor
      · rintro ⟨heq, hu⟩; exact ⟨by rw [← toEC_pow, ← toEC_pow, ← toEC_sub, heq]; rfl, hu⟩
      · rintro ⟨heq, hu⟩; exact ⟨toEC_inj (by rw [toEC_sub, toEC_pow, toEC_pow, heq]; rfl), hu⟩
    have hrhs : ((∃ k : Nat, 1 ≤ k ∧ m = 2 * k + 1) ∧ n = 2 ∧
        toEC α = ⟨-1, 0⟩ ∧ (toEC β = ⟨0, 1⟩ ∨ toEC β = ⟨0, -1⟩)) ↔
        ((∃ k : Nat, 1 ≤ k ∧ m = 2 * k + 1) ∧ n = 2 ∧
        α = ⟨-1, 0⟩ ∧ (β = ⟨0, 1⟩ ∨ β = ⟨0, -1⟩)) := by
      simp
    exact hlhs.trans (hec.trans hrhs)
  · intro m n ε δ α β hm hn hε hδ hα hβ heq
    have hα' : toEC α ≠ 0 := fun h0 => hα (toEC_inj h0)
    have hβ' : toEC β ≠ 0 := fun h0 => hβ (toEC_inj h0)
    have heq' : EuclideanCatalan.QInt.ofInt ε * ((toEC α) ^ m) +
        EuclideanCatalan.QInt.ofInt δ * ((toEC β) ^ n) = 1 := by
      rw [← toEC_pow, ← toEC_pow, ← toEC_ofInt, ← toEC_ofInt, ← toEC_mul, ← toEC_mul, ← toEC_add, heq]; rfl
    have ⟨r1, r2, r3, r4⟩ := h2 hm hn hε hδ hα' hβ' heq'
    rw [isUnitQ_iff_ec, isUnitQ_iff_ec, toEC_norm, toEC_norm]
    exact ⟨r1, r2, r3, r4⟩
  · intro m n ε δ α β hm hn hε hδ hα hβ heq
    have hα' : toEC α ≠ 0 := fun h0 => hα (toEC_inj h0)
    have hβ' : toEC β ≠ 0 := fun h0 => hβ (toEC_inj h0)
    have heq' : EuclideanCatalan.QInt.ofInt ε * ((toEC α) ^ m) +
        EuclideanCatalan.QInt.ofInt δ * ((toEC β) ^ n) = 1 := by
      rw [← toEC_pow, ← toEC_pow, ← toEC_ofInt, ← toEC_ofInt, ← toEC_mul, ← toEC_mul, ← toEC_add, heq]; rfl
    have ⟨r1, r2, r3, r4⟩ := h3 hm hn hε hδ hα' hβ' heq'
    rw [isUnitQ_iff_ec, isUnitQ_iff_ec, toEC_norm, toEC_norm]
    exact ⟨r1, r2, r3, r4⟩

theorem chal_thm3_even_even_and_pell_dichotomy {t c : Int} (hP : IsThreeRingParam t c) :
    (∀ {k l : Nat} {α β : QInt t c}, 1 ≤ k → 1 ≤ l → α ≠ 0 → β ≠ 0 →
      α ^ (2 * k) - β ^ (2 * l) ≠ 1) ∧
    (∀ B : Int, ∃ α β : QInt t c, α ≠ 0 ∧ β ≠ 0 ∧ B ≤ norm α ∧ B ≤ norm β ∧
      α ^ (2 : Nat) + β ^ (2 : Nat) = 1) := by
  have ⟨h1, h2⟩ := EuclideanCatalan.thm3_even_even_and_pell_dichotomy hP
  refine ⟨?_, ?_⟩
  · intro k l α β hk hl hα hβ heq
    exact h1 hk hl (fun h0 => hα (toEC_inj h0)) (fun h0 => hβ (toEC_inj h0))
      (by rw [← toEC_pow, ← toEC_pow, ← toEC_sub, heq]; rfl)
  · intro B
    obtain ⟨α', β', hα', hβ', hnα', hnβ', heq'⟩ := h2 B
    refine ⟨ofEC α', ofEC β', ?_, ?_, ?_, ?_, ?_⟩
    · intro h0; apply hα'; rw [← toEC_ofEC α', h0]; rfl
    · intro h0; apply hβ'; rw [← toEC_ofEC β', h0]; rfl
    · rw [toEC_norm, toEC_ofEC]; exact hnα'
    · rw [toEC_norm, toEC_ofEC]; exact hnβ'
    · exact toEC_inj (by rw [toEC_add, toEC_pow, toEC_pow, toEC_ofEC, toEC_ofEC, heq']; rfl)

theorem chal_thm4_no_equal_odd_signed_catalan {t c : Int} (hP : IsThreeRingParam t c)
    {r : Nat} {ε δ : Int} {α β : QInt t c}
    (hr : 1 ≤ r) (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (2 * r + 1)) + ofInt δ * (β ^ (2 * r + 1)) ≠ 1 := by
  intro heq
  exact EuclideanCatalan.thm4_no_equal_odd_signed_catalan hP hr hε hδ
    (fun h0 => hα (toEC_inj h0)) (fun h0 => hβ (toEC_inj h0))
    (by rw [← toEC_pow, ← toEC_pow, ← toEC_ofInt, ← toEC_ofInt, ← toEC_mul, ← toEC_mul, ← toEC_add, heq]; rfl)

theorem chal_thm5_nonreal_cube_2_3_all_three :
    (∀ {ε δ : Int} {α β : ZSqrtNeg2}, IsSign ε → IsSign δ → α ≠ 0 → β.im ≠ 0 →
      (ofInt ε * (α ^ (2 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔ IsNonReal23Sqrt2 ε δ α β)) ∧
    (∀ {ε δ : Int} {α β : ZOmega7}, IsSign ε → IsSign δ → α ≠ 0 → β.im ≠ 0 →
      (ofInt ε * (α ^ (2 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔ IsNonReal23Omega7 ε δ α β)) ∧
    (∀ {ε δ : Int} {α β : ZOmega11}, IsSign ε → IsSign δ → α ≠ 0 → β.im ≠ 0 →
      (ofInt ε * (α ^ (2 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔ IsNonReal23Omega11 ε δ α β)) := by
  have ⟨h1, h2, h3⟩ := EuclideanCatalan.thm5_nonreal_cube_2_3_all_three
  refine ⟨?_, ?_, ?_⟩
  · intro ε δ α β hε hδ hα hβim
    rw [nonReal23Sqrt2_iff_ec, ← h1 hε hδ (fun h0 => hα (toEC_inj h0)) hβim]
    constructor
    · intro heq; rw [← toEC_pow, ← toEC_pow, ← toEC_ofInt, ← toEC_ofInt, ← toEC_mul, ← toEC_mul, ← toEC_add, heq]; rfl
    · intro heq; exact toEC_inj (by rw [toEC_add, toEC_mul, toEC_mul, toEC_ofInt, toEC_ofInt, toEC_pow, toEC_pow, heq]; rfl)
  · intro ε δ α β hε hδ hα hβim
    rw [nonReal23Omega7_iff_ec, ← h2 hε hδ (fun h0 => hα (toEC_inj h0)) hβim]
    constructor
    · intro heq; rw [← toEC_pow, ← toEC_pow, ← toEC_ofInt, ← toEC_ofInt, ← toEC_mul, ← toEC_mul, ← toEC_add, heq]; rfl
    · intro heq; exact toEC_inj (by rw [toEC_add, toEC_mul, toEC_mul, toEC_ofInt, toEC_ofInt, toEC_pow, toEC_pow, heq]; rfl)
  · intro ε δ α β hε hδ hα hβim
    rw [nonReal23Omega11_iff_ec, ← h3 hε hδ (fun h0 => hα (toEC_inj h0)) hβim]
    constructor
    · intro heq; rw [← toEC_pow, ← toEC_pow, ← toEC_ofInt, ← toEC_ofInt, ← toEC_mul, ← toEC_mul, ← toEC_add, heq]; rfl
    · intro heq; exact toEC_inj (by rw [toEC_add, toEC_mul, toEC_mul, toEC_ofInt, toEC_ofInt, toEC_pow, toEC_pow, heq]; rfl)

theorem chal_thm6_classical_2_3_sqrt2_and_omega11 :
    (∀ {α β : ZSqrtNeg2}, α ≠ 0 → β ≠ 0 →
      (α ^ (2 : Nat) - β ^ (3 : Nat) = 1 ↔ ((α = ⟨3, 0⟩ ∨ α = ⟨-3, 0⟩) ∧ β = ⟨2, 0⟩))) ∧
    (∀ {α β : ZOmega11}, α ≠ 0 → β ≠ 0 →
      (α ^ (2 : Nat) - β ^ (3 : Nat) = 1 ↔
        (((α = ⟨3, 0⟩ ∨ α = ⟨-3, 0⟩) ∧ β = ⟨2, 0⟩) ∨
         ((α = ⟨13, 8⟩ ∨ α = ⟨-13, -8⟩) ∧ β = ⟨6, 2⟩) ∨
         ((α = ⟨21, -8⟩ ∨ α = ⟨-21, 8⟩) ∧ β = ⟨8, -2⟩)))) := by
  have ⟨h1, h2⟩ := EuclideanCatalan.thm6_classical_2_3_sqrt2_and_omega11
  refine ⟨?_, ?_⟩
  · intro α β hα hβ
    have hec := h1 (fun h0 => hα (toEC_inj h0)) (fun h0 => hβ (toEC_inj h0))
    have hlhs : α ^ (2 : Nat) - β ^ (3 : Nat) = 1 ↔ (toEC α) ^ (2 : Nat) - (toEC β) ^ (3 : Nat) = 1 := by
      constructor
      · intro h; rw [← toEC_pow, ← toEC_pow, ← toEC_sub, h]; rfl
      · intro h; exact toEC_inj (by rw [toEC_sub, toEC_pow, toEC_pow, h]; rfl)
    have hrhs : ((toEC α = ⟨3, 0⟩ ∨ toEC α = ⟨-3, 0⟩) ∧ toEC β = ⟨2, 0⟩) ↔
        ((α = ⟨3, 0⟩ ∨ α = ⟨-3, 0⟩) ∧ β = ⟨2, 0⟩) := by
      simp
    exact hlhs.trans (hec.trans hrhs)
  · intro α β hα hβ
    have hec := h2 (fun h0 => hα (toEC_inj h0)) (fun h0 => hβ (toEC_inj h0))
    have hlhs : α ^ (2 : Nat) - β ^ (3 : Nat) = 1 ↔ (toEC α) ^ (2 : Nat) - (toEC β) ^ (3 : Nat) = 1 := by
      constructor
      · intro h; rw [← toEC_pow, ← toEC_pow, ← toEC_sub, h]; rfl
      · intro h; exact toEC_inj (by rw [toEC_sub, toEC_pow, toEC_pow, h]; rfl)
    have hrhs : (((toEC α = ⟨3, 0⟩ ∨ toEC α = ⟨-3, 0⟩) ∧ toEC β = ⟨2, 0⟩) ∨
         ((toEC α = ⟨13, 8⟩ ∨ toEC α = ⟨-13, -8⟩) ∧ toEC β = ⟨6, 2⟩) ∨
         ((toEC α = ⟨21, -8⟩ ∨ toEC α = ⟨-21, 8⟩) ∧ toEC β = ⟨8, -2⟩)) ↔
        (((α = ⟨3, 0⟩ ∨ α = ⟨-3, 0⟩) ∧ β = ⟨2, 0⟩) ∨
         ((α = ⟨13, 8⟩ ∨ α = ⟨-13, -8⟩) ∧ β = ⟨6, 2⟩) ∨
         ((α = ⟨21, -8⟩ ∨ α = ⟨-21, 8⟩) ∧ β = ⟨8, -2⟩)) := by
      simp
    exact hlhs.trans (hec.trans hrhs)

theorem chal_thm7_odd_prime_diff_two_all_three :
    (∀ {p : Nat} {γ1 γ2 : ZOmega7}, IsNatPrime p → 5 ≤ p → γ1 ≠ 0 → γ2 ≠ 0 →
      (γ2 ^ p - γ1 ^ p = ofInt 2 ↔ (γ1 = -1 ∧ γ2 = 1))) ∧
    (∀ {p : Nat} {γ1 γ2 : ZOmega11}, IsNatPrime p → 5 ≤ p → γ1 ≠ 0 → γ2 ≠ 0 →
      (γ2 ^ p - γ1 ^ p = ofInt 2 ↔ (γ1 = -1 ∧ γ2 = 1))) ∧
    (∀ {γ1 γ2 : ZSqrtNeg2}, γ1 ≠ 0 → γ2 ≠ 0 →
      (γ2 ^ (5 : Nat) - γ1 ^ (5 : Nat) = ofInt 2 ↔
        ((γ1 = ⟨-1, 0⟩ ∧ γ2 = ⟨1, 0⟩) ∨
         (γ1 = ⟨-1, 1⟩ ∧ γ2 = ⟨1, 1⟩) ∨
         (γ1 = ⟨-1, -1⟩ ∧ γ2 = ⟨1, -1⟩)))) ∧
    (∀ {p : Nat} {γ1 γ2 : ZSqrtNeg2}, IsNatPrime p → 7 ≤ p → (∃ k : Nat, p = 4 * k + 3) →
      γ1 ≠ 0 → γ2 ≠ 0 → (γ2 ^ p - γ1 ^ p = ofInt 2 ↔ (γ1 = -1 ∧ γ2 = 1))) := by
  have ⟨h1, h2, h3, h4⟩ := EuclideanCatalan.thm7_odd_prime_diff_two_all_three
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p γ1 γ2 hp h5 hγ1 hγ2
    have hec := h1 hp h5 (fun h0 => hγ1 (toEC_inj h0)) (fun h0 => hγ2 (toEC_inj h0))
    have hlhs : γ2 ^ p - γ1 ^ p = ofInt 2 ↔ (toEC γ2) ^ p - (toEC γ1) ^ p = EuclideanCatalan.QInt.ofInt 2 := by
      constructor
      · intro h; rw [← toEC_pow, ← toEC_pow, ← toEC_sub, h]; rfl
      · intro h; exact toEC_inj (by rw [toEC_sub, toEC_pow, toEC_pow, h]; rfl)
    have hrhs : (toEC γ1 = -1 ∧ toEC γ2 = 1) ↔ (γ1 = -1 ∧ γ2 = 1) := by simp
    exact hlhs.trans (hec.trans hrhs)
  · intro p γ1 γ2 hp h5 hγ1 hγ2
    have hec := h2 hp h5 (fun h0 => hγ1 (toEC_inj h0)) (fun h0 => hγ2 (toEC_inj h0))
    have hlhs : γ2 ^ p - γ1 ^ p = ofInt 2 ↔ (toEC γ2) ^ p - (toEC γ1) ^ p = EuclideanCatalan.QInt.ofInt 2 := by
      constructor
      · intro h; rw [← toEC_pow, ← toEC_pow, ← toEC_sub, h]; rfl
      · intro h; exact toEC_inj (by rw [toEC_sub, toEC_pow, toEC_pow, h]; rfl)
    have hrhs : (toEC γ1 = -1 ∧ toEC γ2 = 1) ↔ (γ1 = -1 ∧ γ2 = 1) := by simp
    exact hlhs.trans (hec.trans hrhs)
  · intro γ1 γ2 hγ1 hγ2
    have hec := h3 (fun h0 => hγ1 (toEC_inj h0)) (fun h0 => hγ2 (toEC_inj h0))
    have hlhs : γ2 ^ (5 : Nat) - γ1 ^ (5 : Nat) = ofInt 2 ↔
        (toEC γ2) ^ (5 : Nat) - (toEC γ1) ^ (5 : Nat) = EuclideanCatalan.QInt.ofInt 2 := by
      constructor
      · intro h; rw [← toEC_pow, ← toEC_pow, ← toEC_sub, h]; rfl
      · intro h; exact toEC_inj (by rw [toEC_sub, toEC_pow, toEC_pow, h]; rfl)
    have hrhs : ((toEC γ1 = ⟨-1, 0⟩ ∧ toEC γ2 = ⟨1, 0⟩) ∨
         (toEC γ1 = ⟨-1, 1⟩ ∧ toEC γ2 = ⟨1, 1⟩) ∨
         (toEC γ1 = ⟨-1, -1⟩ ∧ toEC γ2 = ⟨1, -1⟩)) ↔
        ((γ1 = ⟨-1, 0⟩ ∧ γ2 = ⟨1, 0⟩) ∨
         (γ1 = ⟨-1, 1⟩ ∧ γ2 = ⟨1, 1⟩) ∨
         (γ1 = ⟨-1, -1⟩ ∧ γ2 = ⟨1, -1⟩)) := by simp
    exact hlhs.trans (hec.trans hrhs)
  · intro p γ1 γ2 hp h7 hk hγ1 hγ2
    have hec := h4 hp h7 hk (fun h0 => hγ1 (toEC_inj h0)) (fun h0 => hγ2 (toEC_inj h0))
    have hlhs : γ2 ^ p - γ1 ^ p = ofInt 2 ↔ (toEC γ2) ^ p - (toEC γ1) ^ p = EuclideanCatalan.QInt.ofInt 2 := by
      constructor
      · intro h; rw [← toEC_pow, ← toEC_pow, ← toEC_sub, h]; rfl
      · intro h; exact toEC_inj (by rw [toEC_sub, toEC_pow, toEC_pow, h]; rfl)
    have hrhs : (toEC γ1 = -1 ∧ toEC γ2 = 1) ↔ (γ1 = -1 ∧ γ2 = 1) := by simp
    exact hlhs.trans (hec.trans hrhs)

theorem chal_thm8_no_mixed_3_p_coprime_three {t c : Int} (hP : IsThreeRingParam t c)
    {p : Nat} {ε δ : Int} {α β : QInt t c}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hcop3 : IsCoprimeQ β (ofInt 3)) :
    ofInt ε * (α ^ (3 : Nat)) + ofInt δ * (β ^ p) ≠ 1 := by
  intro heq
  have hcop3' : EuclideanCatalan.QInt.IsCoprimeQ (toEC β) (EuclideanCatalan.QInt.ofInt 3) :=
    (isCoprimeQ_iff_ec β (ofInt 3)).mp hcop3
  exact EuclideanCatalan.thm8_no_mixed_3_p_coprime_three hP hp h5 hε hδ
    (fun h0 => hα (toEC_inj h0)) (fun h0 => hβ (toEC_inj h0)) hcop3'
    (by rw [← toEC_pow, ← toEC_pow, ← toEC_ofInt, ← toEC_ofInt, ← toEC_mul, ← toEC_mul, ← toEC_add, heq]; rfl)

theorem chal_thm9_global_classical_three_rings :
    (∀ {m n : Nat} {α β : ZSqrtNeg2}, IsClassicalSolSqrt2 m n α β → α ^ m - β ^ n = 1) ∧
    (∀ {m n : Nat} {α β : ZOmega7}, IsClassicalSolOmega7 m n α β → α ^ m - β ^ n = 1) ∧
    (∀ {m n : Nat} {α β : ZOmega11}, IsClassicalSolOmega11 m n α β → α ^ m - β ^ n = 1) ∧
    (∀ (_hSpec : ChThreeRingsResidualSpec),
      (∀ {m n : Nat} {α β : ZSqrtNeg2}, 2 ≤ m → 2 ≤ n → α ≠ 0 → β ≠ 0 →
        (α ^ m - β ^ n = 1 ↔ IsClassicalSolSqrt2 m n α β)) ∧
      (∀ {m n : Nat} {α β : ZOmega7}, 2 ≤ m → 2 ≤ n → α ≠ 0 → β ≠ 0 →
        (α ^ m - β ^ n = 1 ↔ IsClassicalSolOmega7 m n α β)) ∧
      (∀ {m n : Nat} {α β : ZOmega11}, 2 ≤ m → 2 ≤ n → α ≠ 0 → β ≠ 0 →
        (α ^ m - β ^ n = 1 ↔ IsClassicalSolOmega11 m n α β))) := by
  have ⟨v1, v2, v3, hall⟩ := EuclideanCatalan.thm9_global_classical_three_rings
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n α β h
    exact toEC_inj (by rw [toEC_sub, toEC_pow, toEC_pow, v1 ((classicalSolSqrt2_iff_ec m n α β).mp h)]; rfl)
  · intro m n α β h
    exact toEC_inj (by rw [toEC_sub, toEC_pow, toEC_pow, v2 ((classicalSolOmega7_iff_ec m n α β).mp h)]; rfl)
  · intro m n α β h
    exact toEC_inj (by rw [toEC_sub, toEC_pow, toEC_pow, v3 ((classicalSolOmega11_iff_ec m n α β).mp h)]; rfl)
  · intro hSpec
    have hSpecEC : EuclideanCatalan.ThreeRingsResidualSpec := {
      residual_sqrt2 := fun m n α' β' hm hn hα' hβ' hnuα' hnuβ' hmn h23 heq' => by
        rw [← toEC_ofEC α', ← toEC_ofEC β', ← classicalSolSqrt2_iff_ec]
        refine hSpec.residual_sqrt2 m n (ofEC α') (ofEC β') hm hn
          (fun h0 => hα' (by rw [← toEC_ofEC α', h0]; rfl))
          (fun h0 => hβ' (by rw [← toEC_ofEC β', h0]; rfl))
          (fun hu => hnuα' (by rw [← toEC_ofEC α']; exact (isUnitQ_iff_ec _).mp hu))
          (fun hu => hnuβ' (by rw [← toEC_ofEC β']; exact (isUnitQ_iff_ec _).mp hu))
          hmn h23
          (toEC_inj (by rw [toEC_sub, toEC_pow, toEC_pow, toEC_ofEC, toEC_ofEC, heq']; rfl))
      residual_omega7 := fun m n α' β' hm hn hα' hβ' hmn h23 h32 heq' => by
        rw [← toEC_ofEC α', ← toEC_ofEC β', ← classicalSolOmega7_iff_ec]
        refine hSpec.residual_omega7 m n (ofEC α') (ofEC β') hm hn
          (fun h0 => hα' (by rw [← toEC_ofEC α', h0]; rfl))
          (fun h0 => hβ' (by rw [← toEC_ofEC β', h0]; rfl))
          hmn h23 h32
          (toEC_inj (by rw [toEC_sub, toEC_pow, toEC_pow, toEC_ofEC, toEC_ofEC, heq']; rfl))
      residual_omega11 := fun m n α' β' hm hn hα' hβ' hmn h23 h32 heq' => by
        rw [← toEC_ofEC α', ← toEC_ofEC β', ← classicalSolOmega11_iff_ec]
        refine hSpec.residual_omega11 m n (ofEC α') (ofEC β') hm hn
          (fun h0 => hα' (by rw [← toEC_ofEC α', h0]; rfl))
          (fun h0 => hβ' (by rw [← toEC_ofEC β', h0]; rfl))
          hmn h23 h32
          (toEC_inj (by rw [toEC_sub, toEC_pow, toEC_pow, toEC_ofEC, toEC_ofEC, heq']; rfl))
    }
    have ⟨c1, c2, c3⟩ := hall hSpecEC
    refine ⟨?_, ?_, ?_⟩
    · intro m n α β hm hn hα hβ
      rw [classicalSolSqrt2_iff_ec, ← c1 hm hn (fun h0 => hα (toEC_inj h0)) (fun h0 => hβ (toEC_inj h0))]
      constructor
      · intro h; rw [← toEC_pow, ← toEC_pow, ← toEC_sub, h]; rfl
      · intro h; exact toEC_inj (by rw [toEC_sub, toEC_pow, toEC_pow, h]; rfl)
    · intro m n α β hm hn hα hβ
      rw [classicalSolOmega7_iff_ec, ← c2 hm hn (fun h0 => hα (toEC_inj h0)) (fun h0 => hβ (toEC_inj h0))]
      constructor
      · intro h; rw [← toEC_pow, ← toEC_pow, ← toEC_sub, h]; rfl
      · intro h; exact toEC_inj (by rw [toEC_sub, toEC_pow, toEC_pow, h]; rfl)
    · intro m n α β hm hn hα hβ
      rw [classicalSolOmega11_iff_ec, ← c3 hm hn (fun h0 => hα (toEC_inj h0)) (fun h0 => hβ (toEC_inj h0))]
      constructor
      · intro h; rw [← toEC_pow, ← toEC_pow, ← toEC_sub, h]; rfl
      · intro h; exact toEC_inj (by rw [toEC_sub, toEC_pow, toEC_pow, h]; rfl)

end EuclideanCatalanChallenge