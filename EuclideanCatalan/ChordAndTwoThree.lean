module

public import EuclideanCatalan.UnitsEvenEqualOdd

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# `EuclideanCatalan/ChordAndTwoThree.lean`

Unconditional proofs of Theorems 1.5 and 1.6 across the three norm-Euclidean imaginary
quadratic rings `ℤ[√-2]`, `ℤ[(1 + √-7)/2]`, and `ℤ[(1 + √-11)/2]`:
1. Complete rational 2-isogeny infinite descent `homogeneous_euler_E_sigma` on
   `E_σ(ℚ): V² = U³ + σ Z⁶` (`Z ≥ 1`, `σ ∈ {+1, -1}`);
2. Universal rational-slope chord theorem `thm5_nonreal_cube_2_3_all_three` classifying all
   solutions with `β.im ≠ 0` to `ε α² + δ β³ = 1` across all three rings;
3. Nonzero-base classical `α² - β³ = 1` classification (`α ≠ 0, β ≠ 0`) `thm6_classical_2_3_sqrt2_and_omega11`
   over `ℤ[√-2]` (`2` nonzero-base solutions) and `ℤ[(1 + √-11)/2]` (`6` nonzero-base solutions).
-/

namespace EuclideanCatalan

open QInt

private theorem exists_nat_prime_dvd {n : Nat} (hn : 2 ≤ n) :
    ∃ p : Nat, IsNatPrime p ∧ p ∣ n :=
  exists_prime_factor n hn

/-! ### Section 1: Internal Auxiliary Ring `ℤ[ζ₃]` for Quartic `A⁴ - 3σ A²B² + 3B⁴ = C²` -/

private structure E3 where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace E3

private def ofInt (n : Int) : E3 := ⟨n, 0⟩
private instance : OfNat E3 n := ⟨⟨Int.ofNat n, 0⟩⟩

private def omega  : E3 := ⟨0, 1⟩
private def omega2 : E3 := ⟨-1, -1⟩
private def rho    : E3 := ⟨1, 2⟩

private def add (x y : E3) : E3 := ⟨x.re + y.re, x.im + y.im⟩
private def neg (x : E3) : E3 := ⟨-x.re, -x.im⟩
private def sub (x y : E3) : E3 := ⟨x.re - y.re, x.im - y.im⟩
private def mul (x y : E3) : E3 :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩
private def conj (x : E3) : E3 := ⟨x.re - x.im, -x.im⟩
private def norm (x : E3) : Int := x.re * x.re - x.re * x.im + x.im * x.im

private def epow (x : E3) : Nat → E3
  | 0 => 1
  | k + 1 => mul (epow x k) x

private instance : Add E3 := ⟨add⟩
private instance : Neg E3 := ⟨neg⟩
private instance : Sub E3 := ⟨sub⟩
private instance : Mul E3 := ⟨mul⟩
private instance : Pow E3 Nat := ⟨epow⟩

private theorem ext {x y : E3} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

@[simp] private theorem ofNat_re (n : Nat) : (OfNat.ofNat n : E3).re = Int.ofNat n := rfl
@[simp] private theorem ofNat_im (n : Nat) : (OfNat.ofNat n : E3).im = 0 := rfl
@[simp] private theorem zero_re : (0 : E3).re = 0 := rfl
@[simp] private theorem zero_im : (0 : E3).im = 0 := rfl
@[simp] private theorem one_re  : (1 : E3).re = 1 := rfl
@[simp] private theorem one_im  : (1 : E3).im = 0 := rfl
@[simp] private theorem ofInt_re (n : Int) : (ofInt n).re = n := rfl
@[simp] private theorem ofInt_im (n : Int) : (ofInt n).im = 0 := rfl
@[simp] private theorem add_re (x y : E3) : (x + y).re = x.re + y.re := rfl
@[simp] private theorem add_im (x y : E3) : (x + y).im = x.im + y.im := rfl
@[simp] private theorem neg_re (x : E3) : (-x).re = -x.re := rfl
@[simp] private theorem neg_im (x : E3) : (-x).im = -x.im := rfl
@[simp] private theorem sub_re (x y : E3) : (x - y).re = x.re - y.re := rfl
@[simp] private theorem sub_im (x y : E3) : (x - y).im = x.im - y.im := rfl
@[simp] private theorem mul_re (x y : E3) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] private theorem mul_im (x y : E3) : (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl
@[simp] private theorem conj_re (x : E3) : (conj x).re = x.re - x.im := rfl
@[simp] private theorem conj_im (x : E3) : (conj x).im = -x.im := rfl
@[simp] private theorem pow_zero (x : E3) : x ^ (0 : Nat) = 1 := rfl
@[simp] private theorem pow_succ (x : E3) (k : Nat) : x ^ (k + 1) = (x ^ k) * x := rfl

private theorem one_mul (x : E3) : 1 * x = x := by apply ext <;> simp
private theorem mul_one (x : E3) : x * 1 = x := by apply ext <;> simp <;> omega
private theorem zero_mul (x : E3) : 0 * x = 0 := by apply ext <;> simp
private theorem mul_zero (x : E3) : x * 0 = 0 := by apply ext <;> simp
private theorem pow_two (x : E3) : x ^ (2 : Nat) = x * x := by
  change ((1 : E3) * x) * x = x * x; rw [one_mul]

private theorem add_comm (x y : E3) : x + y = y + x := by apply ext <;> simp <;> omega
private theorem zero_add (x : E3) : 0 + x = x := by apply ext <;> simp
private theorem add_zero (x : E3) : x + 0 = x := by apply ext <;> simp
private theorem sub_eq_add_neg (x y : E3) : x - y = x + (-y) := by apply ext <;> simp <;> omega
private theorem sub_self (x : E3) : x - x = 0 := by apply ext <;> simp

private theorem mul_comm (x y : E3) : x * y = y * x := by apply ext <;> simp <;> grind
private theorem mul_assoc (x y z : E3) : x * y * z = x * (y * z) := by apply ext <;> simp <;> grind
private theorem left_distrib (x y z : E3) : x * (y + z) = x * y + x * z := by apply ext <;> simp <;> grind
private theorem mul_sub (x y z : E3) : x * (y - z) = x * y - x * z := by apply ext <;> simp <;> grind
private theorem neg_mul (x y : E3) : (-x) * y = -(x * y) := by apply ext <;> simp <;> grind
private theorem mul_neg (x y : E3) : x * (-y) = -(x * y) := by apply ext <;> simp <;> grind

private theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by apply ext <;> simp
private theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by apply ext <;> simp

private theorem mul_pow (x y : E3) : ∀ k : Nat, (x * y) ^ k = x ^ k * y ^ k
  | 0 => by apply ext <;> simp
  | k + 1 => by rw [pow_succ, pow_succ, pow_succ, mul_pow x y k]; apply ext <;> simp <;> grind

private theorem mul_conj (x : E3) : x * conj x = ofInt (norm x) := by
  apply ext <;> simp [norm] <;> grind

private theorem four_mul_norm (x : E3) :
    4 * norm x = (2 * x.re - x.im) * (2 * x.re - x.im) + 3 * (x.im * x.im) := by
  unfold norm; grind

private theorem norm_nonneg (x : E3) : 0 ≤ norm x := by
  have h4 := four_mul_norm x
  have h1 := int_sq_nonneg (2 * x.re - x.im)
  have h2 := int_sq_nonneg x.im
  omega

private theorem norm_eq_zero_iff (x : E3) : norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h4 := four_mul_norm x
    have h1 := int_sq_nonneg (2 * x.re - x.im)
    have h2 := int_sq_nonneg x.im
    have him : x.im = 0 := int_sq_eq_zero (by omega)
    have h2re : 2 * x.re - x.im = 0 := int_sq_eq_zero (by omega)
    apply ext
    · simp; omega
    · simpa using him
  · rintro rfl; rfl

private theorem norm_pos {x : E3} (hx : x ≠ 0) : 0 < norm x := by
  have hnn := norm_nonneg x
  have hnz : norm x ≠ 0 := fun h0 => hx ((norm_eq_zero_iff x).mp h0)
  omega

private theorem norm_mul (x y : E3) : norm (x * y) = norm x * norm y := by
  unfold norm; simp; grind

private theorem norm_conj (x : E3) : norm (conj x) = norm x := by
  unfold norm; simp; grind

private theorem norm_pow (x : E3) : ∀ k : Nat, norm (x ^ k) = (norm x) ^ k
  | 0 => by simp [norm]
  | k + 1 => by rw [pow_succ, norm_mul, norm_pow x k, Int.pow_succ]

private theorem norm_rho : norm rho = 3 := by decide

private theorem mul_eq_zero {x y : E3} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have hn : norm x * norm y = 0 := by rw [← norm_mul, h]; rfl
  rcases Int.mul_eq_zero.mp hn with hx | hy
  · exact .inl ((norm_eq_zero_iff x).mp hx)
  · exact .inr ((norm_eq_zero_iff y).mp hy)

private theorem mul_left_cancel {a x y : E3} (ha : a ≠ 0) (h : a * x = a * y) : x = y := by
  have hsub : a * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  rcases mul_eq_zero hsub with h0 | h0
  · exact absurd h0 ha
  · apply ext
    · have : (x - y).re = 0 := congrArg E3.re h0; simp at this; omega
    · have : (x - y).im = 0 := congrArg E3.im h0; simp at this; omega

private def DvdE (a b : E3) : Prop := ∃ c : E3, b = a * c
local infix:50 " ∣ₑ " => DvdE

private theorem dvdE_refl (a : E3) : a ∣ₑ a := ⟨1, (mul_one a).symm⟩
private theorem dvdE_zero (a : E3) : a ∣ₑ 0 := ⟨0, (mul_zero a).symm⟩
private theorem dvdE_trans {a b c : E3} (h1 : a ∣ₑ b) (h2 : b ∣ₑ c) : a ∣ₑ c := by
  rcases h1 with ⟨u, rfl⟩; rcases h2 with ⟨v, rfl⟩; exact ⟨u * v, mul_assoc a u v⟩
private theorem dvdE_add {a x y : E3} (hx : a ∣ₑ x) (hy : a ∣ₑ y) : a ∣ₑ (x + y) := by
  rcases hx with ⟨u, rfl⟩; rcases hy with ⟨v, rfl⟩; exact ⟨u + v, (left_distrib a u v).symm⟩
private theorem dvdE_neg {a x : E3} (hx : a ∣ₑ x) : a ∣ₑ (-x) := by
  rcases hx with ⟨u, rfl⟩; exact ⟨-u, (mul_neg a u).symm⟩
private theorem dvdE_sub {a x y : E3} (hx : a ∣ₑ x) (hy : a ∣ₑ y) : a ∣ₑ (x - y) := by
  rw [sub_eq_add_neg]; exact dvdE_add hx (dvdE_neg hy)
private theorem dvdE_mul_right {a b : E3} (c : E3) (h : a ∣ₑ b) : a ∣ₑ (b * c) := by
  rcases h with ⟨u, rfl⟩; exact ⟨u * c, mul_assoc a u c⟩
private theorem dvdE_mul_left {a b : E3} (c : E3) (h : a ∣ₑ b) : a ∣ₑ (c * b) := by
  rw [mul_comm]; exact dvdE_mul_right c h

private def IsUnitE (u : E3) : Prop := ∃ v : E3, u * v = 1

private theorem isUnitE_iff_norm_eq_one (u : E3) : IsUnitE u ↔ norm u = 1 := by
  constructor
  · rintro ⟨v, huv⟩
    have hn : norm u * norm v = 1 := by rw [← norm_mul, huv]; rfl
    have h1 := norm_nonneg u; have h2 := norm_nonneg v
    have hle1 : norm u ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ norm u := by omega
      have hv1 : 1 ≤ norm v := by
        by_contra hv0; have h0 : norm v = 0 := by omega
        rw [h0] at hn; omega
      have := Int.mul_le_mul hge2 hv1 (by decide) (by omega); omega
    have hne0 : norm u ≠ 0 := by intro h0; rw [h0] at hn; simp at hn
    omega
  · intro hn; exact ⟨conj u, by rw [mul_conj, hn]; rfl⟩

private theorem isUnitE_mul {u v : E3} (hu : IsUnitE u) (hv : IsUnitE v) : IsUnitE (u * v) := by
  rw [isUnitE_iff_norm_eq_one] at *; rw [norm_mul, hu, hv]; rfl

private theorem isUnitE_of_mul_isUnitE_left {u v : E3} (h : IsUnitE (u * v)) : IsUnitE u := by
  rcases h with ⟨w, hw⟩; exact ⟨v * w, by rw [← mul_assoc, hw]⟩

private theorem isUnitE_pow {u : E3} (hu : IsUnitE u) : ∀ k : Nat, IsUnitE (u ^ k)
  | 0 => ⟨1, rfl⟩
  | k + 1 => isUnitE_mul (isUnitE_pow hu k) hu

private theorem int_sq_le_two_cases {y : Int} (h : y * y ≤ 2) :
    y = -1 ∨ y = 0 ∨ y = 1 := by
  by_contra hc
  have h2 : 2 ≤ y ∨ y ≤ -2 := by omega
  rcases h2 with hge | hle
  · have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 2) hge; omega
  · have := int_sq_ge_of_le_neg (by decide : (0 : Int) ≤ 2) hle; omega

private theorem int_sq_ne_five_eight (s : Int) : s * s ≠ 5 ∧ s * s ≠ 8 := by
  by_cases h3 : 3 ≤ s
  · have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 3) h3; omega
  · by_cases hm3 : s ≤ -3
    · have := int_sq_ge_of_le_neg (by decide : (0 : Int) ≤ 3) hm3; omega
    · have : s = -2 ∨ s = -1 ∨ s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem unit_cases {u : E3} (hu : IsUnitE u) :
    u = 1 ∨ u = -1 ∨ u = omega ∨ u = -omega ∨ u = omega2 ∨ u = -omega2 := by
  have hn : norm u = 1 := (isUnitE_iff_norm_eq_one u).mp hu
  have h4 := four_mul_norm u
  rw [hn] at h4
  have h1 := int_sq_nonneg (2 * u.re - u.im)
  have him_cases := int_sq_le_two_cases (by omega : u.im * u.im ≤ 2)
  rcases u with ⟨a, b⟩; simp at h4 him_cases
  rcases him_cases with rfl | rfl | rfl
  · have hs : (2 * a + 1) * (2 * a + 1) ≤ 2 := by
      have : (2 * a - -1) = 2 * a + 1 := by omega
      rw [this] at h4; omega
    rcases int_sq_le_two_cases hs with h | h | h
    · have : a = -1 := by omega
      subst this; exact .inr (.inr (.inr (.inr (.inl rfl))))
    · omega
    · have : a = 0 := by omega
      subst this; exact .inr (.inr (.inr (.inl rfl)))
  · have hs : a * a ≤ 2 := by
      have : (2 * a - 0) * (2 * a - 0) = 4 * (a * a) := by grind
      rw [this] at h4; omega
    rcases int_sq_le_two_cases hs with rfl | rfl | rfl
    · exact .inr (.inl rfl)
    · omega
    · exact .inl rfl
  · have hs : (2 * a - 1) * (2 * a - 1) ≤ 2 := by omega
    rcases int_sq_le_two_cases hs with h | h | h
    · have : a = 0 := by omega
      subst this; exact .inr (.inr (.inl rfl))
    · omega
    · have : a = 1 := by omega
      subst this; exact .inr (.inr (.inr (.inr (.inr rfl))))

private theorem norm_ge_three_of_nonunit {z : E3} (hz : z ≠ 0) (hnu : ¬IsUnitE z) :
    3 ≤ norm z := by
  have hp := norm_pos hz
  have hne1 : norm z ≠ 1 := fun h1 => hnu ((isUnitE_iff_norm_eq_one z).mpr h1)
  have hne2 : norm z ≠ 2 := by
    intro h
    have h4 := four_mul_norm z; rw [h] at h4
    have h1 := int_sq_nonneg (2 * z.re - z.im)
    rcases int_sq_le_two_cases (by omega : z.im * z.im ≤ 2) with hb | hb | hb
    · rw [hb] at h4; have := (int_sq_ne_five_eight (2 * z.re - -1)).1; omega
    · rw [hb] at h4; have := (int_sq_ne_five_eight (2 * z.re - 0)).2; omega
    · rw [hb] at h4; have := (int_sq_ne_five_eight (2 * z.re - 1)).1; omega
  omega

private def quo (a b : E3) : E3 :=
  let n := norm b
  if n = 0 then 0 else ⟨(a * conj b).re / n, (a * conj b).im / n⟩

private def rem (a b : E3) : E3 := a - b * quo a b

private theorem quo_add_rem (a b : E3) : b * quo a b + rem a b = a := by
  unfold rem; apply ext <;> simp <;> omega

private theorem norm_rem_lt (a b : E3) (hb : b ≠ 0) : norm (rem a b) < norm b := by
  have hn_pos : 0 < norm b := norm_pos hb
  have hn_ne : norm b ≠ 0 := by omega
  let N := norm b
  let u := a * conj b
  have hprod : rem a b * conj b = ⟨u.re % N, u.im % N⟩ := by
    have hrem_mul : rem a b * conj b = u - (b * conj b) * quo a b := by
      unfold rem
      have : (a - b * quo a b) * conj b = a * conj b - (b * conj b) * quo a b := by
        apply ext <;> simp <;> grind
      exact this
    rw [hrem_mul, mul_conj]; unfold quo; simp [hn_ne]
    have hN1 := Int.mul_ediv_add_emod (a * conj b).re (norm b)
    have hN2 := Int.mul_ediv_add_emod (a * conj b).im (norm b)
    apply ext <;> simp [u, N] at hN1 hN2 ⊢ <;> omega
  have hr1_lo : 0 ≤ u.re % N := Int.emod_nonneg u.re hn_ne
  have hr1_hi : u.re % N < N := Int.emod_lt_of_pos u.re hn_pos
  have hr2_lo : 0 ≤ u.im % N := Int.emod_nonneg u.im hn_ne
  have hr2_hi : u.im % N < N := Int.emod_lt_of_pos u.im hn_pos
  have hnorm_prod : norm (rem a b) * N < N * N := by
    have heq : norm (rem a b) * N = norm (rem a b * conj b) := by rw [norm_mul, norm_conj]
    rw [heq, hprod]; unfold norm; simp
    by_cases hle : u.re % N ≤ u.im % N
    · have h1 := Int.mul_le_mul_of_nonneg_left hle hr1_lo
      have h2 : (u.im % N) * (u.im % N) ≤ (N - 1) * (N - 1) :=
        Int.mul_le_mul (by omega) (by omega) hr2_lo (by omega)
      have h3 : N * N - (N - 1) * (N - 1) = 2 * N - 1 := by grind
      omega
    · have hle2 : u.im % N ≤ u.re % N := by omega
      have h1 : (u.im % N) * (u.im % N) ≤ (u.re % N) * (u.im % N) := by
        have := Int.mul_le_mul_of_nonneg_left hle2 hr2_lo
        have hc : (u.im % N) * (u.re % N) = (u.re % N) * (u.im % N) := by grind
        omega
      have h2 : (u.re % N) * (u.re % N) ≤ (N - 1) * (N - 1) :=
        Int.mul_le_mul (by omega) (by omega) hr1_lo (by omega)
      have h3 : N * N - (N - 1) * (N - 1) = 2 * N - 1 := by grind
      omega
  by_contra hge
  have hmul : N * N ≤ norm (rem a b) * N := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  omega

private theorem exists_bezout_gcd (a b : E3) :
    ∃ g u v : E3, (g ∣ₑ a) ∧ (g ∣ₑ b) ∧ (u * a + v * b = g) := by
  have wf : ∀ n : Nat, ∀ a b : E3, (norm b).toNat = n →
      ∃ g u v : E3, (g ∣ₑ a) ∧ (g ∣ₑ b) ∧ (u * a + v * b = g) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hbn
      by_cases hb : b = 0
      · subst hb; exact ⟨a, 1, 0, dvdE_refl a, dvdE_zero a, by rw [one_mul, zero_mul, add_zero]⟩
      · let r := rem a b; let q := quo a b
        have hlt_int : norm r < norm b := norm_rem_lt a b hb
        have hr_nn := norm_nonneg r; have hb_pos := norm_pos hb
        obtain ⟨g, u1, v1, hgb, hgr, hbez⟩ := ih (norm r).toNat (by omega) b r rfl
        have hga : g ∣ₑ a := by rw [← quo_add_rem a b]; exact dvdE_add (dvdE_mul_right q hgb) hgr
        refine ⟨g, v1, u1 - v1 * q, hga, hgb, ?_⟩
        rw [← hbez]; change v1 * a + (u1 - v1 * q) * b = u1 * b + v1 * (a - b * q)
        apply ext <;> simp <;> grind
  exact wf (norm b).toNat a b rfl

private def IsCoprimeE (a b : E3) : Prop := ∃ u v : E3, u * a + v * b = 1

private theorem isCoprimeE_iff_no_common_nonunit (a b : E3) :
    IsCoprimeE a b ↔ ∀ d : E3, (d ∣ₑ a) → (d ∣ₑ b) → IsUnitE d := by
  constructor
  · rintro ⟨u, v, huv⟩ d ⟨ca, rfl⟩ ⟨cb, rfl⟩
    refine ⟨u * ca + v * cb, ?_⟩
    have : d * (u * ca + v * cb) = u * (d * ca) + v * (d * cb) := by apply ext <;> simp <;> grind
    rw [this, huv]
  · intro hcommon
    obtain ⟨g, u, v, hga, hgb, hbez⟩ := exists_bezout_gcd a b
    obtain ⟨w, hgw⟩ := hcommon g hga hgb
    refine ⟨w * u, w * v, ?_⟩
    have : (w * u) * a + (w * v) * b = g * w := by rw [← hbez]; apply ext <;> simp <;> grind
    rw [this, hgw]

private theorem euclid_dvdE {a b c : E3} (hcop : IsCoprimeE a b) (hdvd : a ∣ₑ (b * c)) :
    a ∣ₑ c := by
  rcases hcop with ⟨u, v, huv⟩; rcases hdvd with ⟨k, hbc⟩
  refine ⟨u * c + v * k, ?_⟩
  have h1 : c = (u * a + v * b) * c := by rw [huv, one_mul]
  have h2 : (u * a + v * b) * c = a * (u * c) + (b * c) * v := by apply ext <;> simp <;> grind
  have h3 : a * (u * c) + (a * k) * v = a * (u * c + v * k) := by apply ext <;> simp <;> grind
  calc
    c = (u * a + v * b) * c := h1
    _ = a * (u * c) + (b * c) * v := h2
    _ = a * (u * c) + (a * k) * v := by rw [hbc]
    _ = a * (u * c + v * k) := h3

private theorem isCoprimeE_mul_left {a b c : E3} (hab : IsCoprimeE a c) (hbc : IsCoprimeE b c) :
    IsCoprimeE (a * b) c := by
  rcases hab with ⟨u1, v1, h1⟩; rcases hbc with ⟨u2, v2, h2⟩
  refine ⟨u1 * u2, u1 * a * v2 + v1 * v2 * c + v1 * u2 * b, ?_⟩
  have : (u1 * u2) * (a * b) + (u1 * a * v2 + v1 * v2 * c + v1 * u2 * b) * c =
      (u1 * a + v1 * c) * (u2 * b + v2 * c) := by apply ext <;> simp <;> grind
  rw [this, h1, h2, one_mul]

private theorem isCoprimeE_pow_left {a b : E3} (h : IsCoprimeE a b) : ∀ k : Nat, IsCoprimeE (a ^ k) b
  | 0 => ⟨1, 0, by change 1 * 1 + 0 * b = 1; rw [one_mul, zero_mul, add_zero]⟩
  | k + 1 => by rw [pow_succ]; exact isCoprimeE_mul_left (isCoprimeE_pow_left h k) h

private def IrreducibleE (p : E3) : Prop :=
  p ≠ 0 ∧ ¬IsUnitE p ∧ ∀ x y : E3, p = x * y → IsUnitE x ∨ IsUnitE y

private def PrimeE (p : E3) : Prop :=
  p ≠ 0 ∧ ¬IsUnitE p ∧ ∀ a b : E3, (p ∣ₑ (a * b)) → (p ∣ₑ a) ∨ (p ∣ₑ b)

private theorem primeE_of_irreducibleE {p : E3} (hirr : IrreducibleE p) : PrimeE p := by
  rcases hirr with ⟨hp0, hpnu, hfac⟩
  refine ⟨hp0, hpnu, ?_⟩
  intro a b hab
  by_cases hpa : p ∣ₑ a
  · exact .inl hpa
  · right
    have hcop : IsCoprimeE p a := by
      rw [isCoprimeE_iff_no_common_nonunit]
      intro d ⟨k, hpk⟩ hda
      rcases hfac d k hpk with hdu | ⟨kinv, hkinv⟩
      · exact hdu
      · exfalso
        have hpd : p ∣ₑ d := ⟨kinv, by rw [hpk, mul_assoc, hkinv, mul_one]⟩
        exact hpa (dvdE_trans hpd hda)
    exact euclid_dvdE hcop hab

private theorem exists_primeE_dvd {c : E3} (hc0 : c ≠ 0) (hcnu : ¬IsUnitE c) :
    ∃ p : E3, PrimeE p ∧ (p ∣ₑ c) := by
  have wf : ∀ n : Nat, ∀ c : E3, (norm c).toNat = n → c ≠ 0 → ¬IsUnitE c →
      ∃ p : E3, PrimeE p ∧ (p ∣ₑ c) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro c hcn hc0 hcnu
      by_cases hirr : IrreducibleE c
      · exact ⟨c, primeE_of_irreducibleE hirr, dvdE_refl c⟩
      · unfold IrreducibleE at hirr
        have hsplit : ∃ x y : E3, c = x * y ∧ ¬IsUnitE x ∧ ¬IsUnitE y := by
          by_contra hall; apply hirr; refine ⟨hc0, hcnu, ?_⟩
          intro x y hxy; by_contra hneither
          exact hall ⟨x, y, hxy, fun hx => hneither (.inl hx), fun hy => hneither (.inr hy)⟩
        rcases hsplit with ⟨x, y, rfl, hxnu, hynu⟩
        have hx0 : x ≠ 0 := fun h0 => hc0 (by rw [h0, zero_mul])
        have hy0 : y ≠ 0 := fun h0 => hc0 (by rw [h0, mul_zero])
        have hnx : 3 ≤ norm x := norm_ge_three_of_nonunit hx0 hxnu
        have hny : 3 ≤ norm y := norm_ge_three_of_nonunit hy0 hynu
        have hlt_int : norm x < norm (x * y) := by
          rw [norm_mul]
          have := Int.mul_le_mul_of_nonneg_left hny (by omega : 0 ≤ norm x); omega
        obtain ⟨p, hp, hpx⟩ := ih (norm x).toNat (by omega) x rfl hx0 hxnu
        exact ⟨p, hp, dvdE_mul_right y hpx⟩
  exact wf (norm c).toNat c rfl hc0 hcnu

private theorem one_pow_e3 : ∀ k : Nat, (1 : E3) ^ k = 1
  | 0 => rfl
  | k + 1 => by rw [pow_succ, one_pow_e3 k, mul_one]

private theorem coprimeE_mul_eq_unit_mul_pow {a b u c : E3} {k : Nat}
    (hk : 1 ≤ k) (hcop : IsCoprimeE a b) (hu : IsUnitE u) (heq : a * b = u * (c ^ k)) :
    ∃ u1 a1 u2 b1 : E3,
      IsUnitE u1 ∧ IsUnitE u2 ∧ a = u1 * (a1 ^ k) ∧ b = u2 * (b1 ^ k) := by
  by_cases hc0 : c = 0
  · subst hc0
    have h0k : (0 : E3) ^ k = 0 := by cases k with | zero => omega | succ m => rw [pow_succ, mul_zero]
    rw [h0k, mul_zero] at heq
    rcases mul_eq_zero heq with rfl | rfl
    · have hbu : IsUnitE b := by
        rcases hcop with ⟨x, y, hxy⟩; rw [mul_zero, zero_add] at hxy; exact ⟨y, by rw [mul_comm, hxy]⟩
      exact ⟨1, 0, b, 1, ⟨1, one_mul 1⟩, hbu, by rw [h0k, mul_zero], by rw [one_pow_e3, mul_one]⟩
    · have hau : IsUnitE a := by
        rcases hcop with ⟨x, y, hxy⟩; rw [mul_zero, add_zero] at hxy; exact ⟨x, by rw [mul_comm, hxy]⟩
      exact ⟨a, 1, 1, 0, hau, ⟨1, one_mul 1⟩, by rw [one_pow_e3, mul_one], by rw [h0k, mul_zero]⟩
  · have wf : ∀ n : Nat, ∀ a b u c : E3, (norm c).toNat = n → c ≠ 0 →
        IsCoprimeE a b → a * b = u * (c ^ k) → IsUnitE u →
        ∃ u1 a1 u2 b1 : E3,
          IsUnitE u1 ∧ IsUnitE u2 ∧ a = u1 * (a1 ^ k) ∧ b = u2 * (b1 ^ k) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro a b u c hcn hc0 hcop heq hu
        by_cases hc_unit : IsUnitE c
        · have hab_unit : IsUnitE (a * b) := by rw [heq]; exact isUnitE_mul hu (isUnitE_pow hc_unit k)
          exact ⟨a, 1, b, 1, isUnitE_of_mul_isUnitE_left hab_unit,
                 isUnitE_of_mul_isUnitE_left (by rw [mul_comm]; exact hab_unit),
                 by rw [one_pow_e3, mul_one], by rw [one_pow_e3, mul_one]⟩
        · obtain ⟨p, hp, c', rfl⟩ := exists_primeE_dvd hc0 hc_unit
          have hc'0 : c' ≠ 0 := fun h0 => hc0 (by rw [h0, mul_zero])
          have hnp : 3 ≤ norm p := norm_ge_three_of_nonunit hp.1 hp.2.1
          have hnc' : 1 ≤ norm c' := norm_pos hc'0
          have hlt_int : norm c' < norm (p * c') := by
            rw [norm_mul]
            have := Int.mul_le_mul_of_nonneg_right hnp (by omega : 0 ≤ norm c')
            omega
          have hlt_nat : (norm c').toNat < n := by rw [← hcn]; omega
          have hpk_dvd_ab : (p ^ k) ∣ₑ (a * b) := ⟨u * (c' ^ k), by rw [heq, mul_pow]; apply ext <;> simp <;> grind⟩
          have hp_dvd_ab : p ∣ₑ (a * b) := by
            have hp_pk : p ∣ₑ (p ^ k) := by
              cases k with | zero => omega | succ m => exact ⟨p ^ m, by rw [pow_succ, mul_comm]⟩
            exact dvdE_trans hp_pk hpk_dvd_ab
          have hpk0 : p ^ k ≠ 0 := by
            intro h0; have hn0 : norm (p ^ k) = 0 := by rw [h0]; rfl
            rw [norm_pow] at hn0; have := int_pow_pos (by omega : 0 < norm p) k; omega
          rcases hp.2.2 a b hp_dvd_ab with hpa | hpb
          · have hcop_pb : IsCoprimeE p b := by
              rw [isCoprimeE_iff_no_common_nonunit]
              intro d hdp hdb; exact (isCoprimeE_iff_no_common_nonunit a b).mp hcop d (dvdE_trans hdp hpa) hdb
            obtain ⟨a', rfl⟩ := euclid_dvdE (isCoprimeE_pow_left hcop_pb k) (by rw [mul_comm]; exact hpk_dvd_ab)
            have heq' : a' * b = u * (c' ^ k) := by
              apply mul_left_cancel hpk0
              have : (p ^ k) * (a' * b) = ((p ^ k) * a') * b := (mul_assoc _ _ _).symm
              rw [this, heq, mul_pow]; apply ext <;> simp <;> grind
            have hcop' : IsCoprimeE a' b := by
              rw [isCoprimeE_iff_no_common_nonunit]
              intro d hda' hdb
              exact (isCoprimeE_iff_no_common_nonunit ((p ^ k) * a') b).mp hcop d (dvdE_mul_left (p ^ k) hda') hdb
            obtain ⟨u1, a1, u2, b1, hu1, hu2, rfl, rfl⟩ :=
              ih (norm c').toNat hlt_nat a' b u c' rfl hc'0 hcop' heq' hu
            refine ⟨u1, p * a1, u2, b1, hu1, hu2, ?_, rfl⟩
            rw [mul_pow]; apply ext <;> simp <;> grind
          · have hcop_pa : IsCoprimeE p a := by
              rw [isCoprimeE_iff_no_common_nonunit]
              intro d hdp hda; exact (isCoprimeE_iff_no_common_nonunit a b).mp hcop d hda (dvdE_trans hdp hpb)
            obtain ⟨b', rfl⟩ := euclid_dvdE (isCoprimeE_pow_left hcop_pa k) hpk_dvd_ab
            have heq' : a * b' = u * (c' ^ k) := by
              apply mul_left_cancel hpk0
              have : (p ^ k) * (a * b') = a * ((p ^ k) * b') := by apply ext <;> simp <;> grind
              rw [this, heq, mul_pow]; apply ext <;> simp <;> grind
            have hcop' : IsCoprimeE a b' := by
              rw [isCoprimeE_iff_no_common_nonunit]
              intro d hda hdb'
              exact (isCoprimeE_iff_no_common_nonunit a ((p ^ k) * b')).mp hcop d hda (dvdE_mul_left (p ^ k) hdb')
            obtain ⟨u1, a1, u2, b1, hu1, hu2, rfl, rfl⟩ :=
              ih (norm c').toNat hlt_nat a b' u c' rfl hc'0 hcop' heq' hu
            refine ⟨u1, a1, u2, p * b1, hu1, hu2, rfl, ?_⟩
            rw [mul_pow]; apply ext <;> simp <;> grind
    exact wf (norm c).toNat a b u c rfl hc0 hcop heq hu

private theorem rho_dvd_iff (z : E3) : (rho ∣ₑ z) ↔ (z.re + z.im) % 3 = 0 := by
  constructor
  · rintro ⟨c, rfl⟩; simp [rho]; omega
  · intro h
    refine ⟨⟨(2 * z.im - z.re) / 3, (z.im - 2 * z.re) / 3⟩, ?_⟩
    apply ext <;> simp [rho] <;> omega

private theorem unit_eq_pm_sq {u : E3} (hu : IsUnitE u) :
    ∃ v : E3, IsUnitE v ∧ (u = v ^ (2 : Nat) ∨ u = -(v ^ (2 : Nat))) := by
  rcases unit_cases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, ⟨1, by decide⟩, .inl (by decide)⟩
  · exact ⟨1, ⟨1, by decide⟩, .inr (by decide)⟩
  · exact ⟨omega2, ⟨omega, by decide⟩, .inl (by decide)⟩
  · exact ⟨omega2, ⟨omega, by decide⟩, .inr (by decide)⟩
  · exact ⟨omega, ⟨omega2, by decide⟩, .inl (by decide)⟩
  · exact ⟨omega, ⟨omega2, by decide⟩, .inr (by decide)⟩

end E3

/-! ### Section 2: Rational 2-Isogeny Infinite Descent on `E_σ(ℚ): V² = U³ + σ Z⁶` -/

private theorem nat_cast_add (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := rfl
private theorem nat_cast_mul (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := rfl

private theorem nat_cast_pow (a : Nat) : ∀ k : Nat, ((a ^ k : Nat) : Int) = (a : Int) ^ k
  | 0 => rfl
  | k + 1 => by rw [Nat.pow_succ, nat_cast_mul, Int.pow_succ, nat_cast_pow a k]

private theorem int_dvd_iff_natAbs {p : Nat} {x : Int} :
    ((p : Int) ∣ x) ↔ (p ∣ x.natAbs) := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q.natAbs, ?_⟩
    have habs := congrArg Int.natAbs hq
    rw [Int.natAbs_mul] at habs
    have hp_abs : ((p : Int)).natAbs = p := rfl
    rw [hp_abs] at habs; exact habs
  · rintro ⟨k, hk⟩
    by_cases hx : 0 ≤ x
    · refine ⟨(k : Int), ?_⟩
      have h1 : (x.natAbs : Int) = x := Int.ofNat_natAbs_of_nonneg hx
      rw [← h1, hk, nat_cast_mul]
    · refine ⟨-(k : Int), ?_⟩
      have h1 : (x.natAbs : Int) = -x := Int.ofNat_natAbs_of_nonpos (by omega)
      have h2 : ((p * k : Nat) : Int) = -x := by rw [← hk]; exact h1
      rw [nat_cast_mul] at h2; grind

private theorem dvd_mul_right_nat (a b : Nat) : b ∣ a * b := ⟨a, Nat.mul_comm a b⟩

private theorem pos_of_mul_pos_left {a b : Nat} (h : 1 ≤ a * b) : 1 ≤ a := by
  by_cases ha : a = 0
  · rw [ha, Nat.zero_mul] at h; omega
  · omega

private theorem pos_of_mul_pos_right {a b : Nat} (h : 1 ≤ a * b) : 1 ≤ b := by
  by_cases hb : b = 0
  · rw [hb, Nat.mul_zero] at h; omega
  · omega

private theorem pos_of_pow_pos {a k : Nat} (hk : 1 ≤ k) (h : 1 ≤ a ^ k) : 1 ≤ a := by
  by_cases ha : a = 0
  · rw [ha, Nat.zero_pow (by omega)] at h; omega
  · omega

private theorem pos_of_dvd_pos {d n : Nat} (hn : 1 ≤ n) (hd : d ∣ n) : 1 ≤ d := by
  rcases hd with ⟨k, rfl⟩; exact pos_of_mul_pos_left hn

private theorem nat_mod_zero_of_dvd {m n : Nat} (h : m ∣ n) : n % m = 0 := by
  rcases h with ⟨k, rfl⟩; exact Nat.mul_mod_right m k

private theorem nat_eq_of_pow_eq {a b k : Nat} (hk : 1 ≤ k) (heq : a ^ k = b ^ k) : a = b := by
  by_contra hne
  by_cases hlt : a < b
  · have h2 : (a + 1) ^ k ≤ b ^ k := Nat.pow_le_pow_left (by omega) k
    have h3 : a ^ k < (a + 1) ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  · have h2 : (b + 1) ^ k ≤ a ^ k := Nat.pow_le_pow_left (by omega) k
    have h3 : b ^ k < (b + 1) ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
    omega

private theorem nat_sq_mod3 (n : Nat) : (n * n) % 3 = 0 ∨ (n * n) % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hm := Nat.mul_mod n n 3
  rcases h with h1 | h1 | h1 <;> rw [h1] at hm <;> omega

private theorem nat_odd_sq_mod8 {n : Nat} (h : n % 2 = 1) : (n * n) % 8 = 1 := by
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  have hm := Nat.mul_mod n n 8
  rcases h8 with h1 | h1 | h1 | h1 <;> rw [h1] at hm <;> omega

private theorem nat_odd_pow4_mod8 {n : Nat} (h : n % 2 = 1) : (n ^ 4) % 8 = 1 := by
  have h4 : n ^ 4 = (n * n) * (n * n) := by simp [Nat.pow_succ]; grind
  rw [h4]
  have hs := nat_odd_sq_mod8 h
  have hm := Nat.mul_mod (n * n) (n * n) 8
  rw [hs] at hm; omega

private theorem int_sq_mod8_ne_five (m : Int) : (m * m) % 8 ≠ 5 := by
  have h0 : 0 ≤ m % 8 ∧ m % 8 < 8 :=
    ⟨Int.emod_nonneg m (by decide), Int.emod_lt_of_pos m (by decide)⟩
  have hm := Int.mul_emod m m 8
  have hc : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨
            m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
  rcases hc with h | h | h | h | h | h | h | h <;> rw [h] at hm <;> omega

private theorem int_sq_mod3_zero {m : Int} (h : (m * m) % 3 = 0) : m % 3 = 0 := by
  have h0 : 0 ≤ m % 3 ∧ m % 3 < 3 :=
    ⟨Int.emod_nonneg m (by decide), Int.emod_lt_of_pos m (by decide)⟩
  have hm := Int.mul_emod m m 3
  have hc : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hc with h1 | h1 | h1 <;> rw [h1] at hm <;> omega

private theorem nat_prime_two : IsNatPrime 2 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have := pos_of_dvd_pos (by decide) hd
  have := Nat.le_of_dvd (by decide) hd
  omega

private theorem nat_prime_three : IsNatPrime 3 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have := pos_of_dvd_pos (by decide) hd
  have := Nat.le_of_dvd (by decide) hd
  by_cases hd2 : d = 2
  · rw [hd2] at hd; rcases hd with ⟨k, hk⟩; omega
  · omega

private theorem nat_prime_dvd_sq {p w : Nat} (hp : IsNatPrime p) (h : p ∣ w * w) : p ∣ w := by
  rcases nat_prime_dvd_mul hp h with hw | hw <;> exact hw

private theorem dvd_three_of_sq_mod3_zero {a : Nat} (h : (a * a) % 3 = 0) : 3 ∣ a :=
  nat_prime_dvd_sq (w := a) nat_prime_three ⟨(a * a) / 3, by omega⟩

private theorem nat_prime_dvd_pow {p a : Nat} (hp : IsNatPrime p) :
    ∀ k : Nat, p ∣ a ^ k → p ∣ a
  | 0, h => by exfalso; rw [Nat.pow_zero] at h; have := Nat.le_of_dvd (by decide) h; have := hp.1; omega
  | k + 1, h => by
    rw [Nat.pow_succ] at h
    rcases nat_prime_dvd_mul hp h with hk | ha
    · exact nat_prime_dvd_pow hp k hk
    · exact ha

private theorem int_prime_dvd_sq {p : Nat} {y : Int}
    (hp : IsNatPrime p) (h : (p : Int) ∣ y * y) : (p : Int) ∣ y := by
  rw [int_dvd_iff_natAbs] at h ⊢
  rw [Int.natAbs_mul] at h
  exact nat_prime_dvd_sq hp h

private theorem int_prime_dvd_cube {p : Nat} {y : Int}
    (hp : IsNatPrime p) (h : (p : Int) ∣ y * y * y) : (p : Int) ∣ y := by
  rw [int_dvd_iff_natAbs] at h ⊢
  rw [Int.natAbs_mul, Int.natAbs_mul] at h
  have h3 : y.natAbs * y.natAbs * y.natAbs = y.natAbs ^ 3 := by simp [Nat.pow_succ]
  rw [h3] at h
  exact nat_prime_dvd_pow hp 3 h

private theorem nat_coprime_of_no_common_prime {a b : Nat}
    (h : ∀ p : Nat, IsNatPrime p → p ∣ a → p ∣ b → False) : Nat.Coprime a b := by
  unfold Nat.Coprime
  by_contra hne
  have hg_pos : 0 < Nat.gcd a b := by
    by_cases h0 : Nat.gcd a b = 0
    · exfalso; exact h 2 nat_prime_two
        (by have := Nat.gcd_dvd_left a b; rw [h0] at this; rcases this with ⟨k, hk⟩; exact ⟨0, by omega⟩)
        (by have := Nat.gcd_dvd_right a b; rw [h0] at this; rcases this with ⟨k, hk⟩; exact ⟨0, by omega⟩)
    · omega
  obtain ⟨p, hp, hpg⟩ := exists_nat_prime_dvd (by omega : 2 ≤ Nat.gcd a b)
  exact h p hp (Nat.dvd_trans hpg (Nat.gcd_dvd_left a b))
               (Nat.dvd_trans hpg (Nat.gcd_dvd_right a b))

private theorem nat_not_common_prime {a b p : Nat}
    (hcop : Nat.Coprime a b) (hp : IsNatPrime p) (ha : p ∣ a) (hb : p ∣ b) : False := by
  have hg : p ∣ Nat.gcd a b := Nat.dvd_gcd ha hb
  rw [hcop] at hg
  have := Nat.le_of_dvd (by decide) hg
  have := hp.1
  omega

private theorem int_bezout_of_nat_coprime :
    ∀ b a : Nat, Nat.Coprime a b → ∃ u v : Int, u * (a : Int) + v * (b : Int) = 1 := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hcop
    by_cases hb0 : b = 0
    · rw [hb0] at hcop ⊢
      have ha1 : a = 1 := by simpa [Nat.Coprime] using hcop
      rw [ha1]; exact ⟨1, 0, rfl⟩
    · have hlt : a % b < b := Nat.mod_lt a (by omega)
      have hcop' : Nat.Coprime b (a % b) := by
        unfold Nat.Coprime at hcop ⊢
        rw [Nat.gcd_comm b (a % b), ← Nat.gcd_rec b a, Nat.gcd_comm b a]; exact hcop
      obtain ⟨u1, v1, huv⟩ := ih (a % b) hlt b hcop'
      let q : Int := ((a / b : Nat) : Int)
      have hdiv : (a : Int) = (b : Int) * q + ((a % b : Nat) : Int) := by
        have hcast := congrArg (fun n : Nat => (n : Int)) (Nat.div_add_mod a b).symm
        rw [nat_cast_add, nat_cast_mul] at hcast; exact hcast
      refine ⟨v1, u1 - v1 * q, ?_⟩
      have hrem : (a : Int) - (b : Int) * q = ((a % b : Nat) : Int) := by omega
      have hrew : v1 * (a : Int) + (u1 - v1 * q) * (b : Int) =
          u1 * (b : Int) + v1 * ((a : Int) - (b : Int) * q) := by grind
      rw [hrew, hrem, huv]

private theorem q2_to_q1_step {σ : Int} {s r : Nat} {M : Int}
    (hσ : IsSign σ) (hs1 : 1 ≤ s) (hr1 : 1 ≤ r) (hcop : Nat.Coprime s r)
    (heq : (s : Int) ^ (4 : Nat) + 6 * σ * ((s : Int) ^ (2 : Nat)) * ((r : Int) ^ (2 : Nat)) -
           3 * ((r : Int) ^ (4 : Nat)) = M * M) :
    ∃ (A' B' : Nat) (C' : Int),
      1 ≤ A' ∧ 1 ≤ B' ∧ Nat.Coprime A' B' ∧ A' % 3 ≠ 0 ∧ A' * B' = r ∧
      (A' : Int) ^ (4 : Nat) - 3 * σ * ((A' : Int) ^ (2 : Nat)) * ((B' : Int) ^ (2 : Nat)) +
        3 * ((B' : Int) ^ (4 : Nat)) = C' * C' := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> rfl
  have hs_not3 : s % 3 ≠ 0 := by
    intro hs0
    obtain ⟨s1, rfl⟩ : ∃ s1, s = 3 * s1 := ⟨s / 3, by omega⟩
    have hM3 : M % 3 = 0 := by
      have hfac3 : ((3 * s1 : Nat) : Int) ^ (4 : Nat) +
          6 * σ * (((3 * s1 : Nat) : Int) ^ (2 : Nat)) * ((r : Int) ^ (2 : Nat)) -
          3 * ((r : Int) ^ (4 : Nat)) =
          3 * (27 * ((s1 : Int) ^ (4 : Nat)) +
               18 * σ * ((s1 : Int) ^ (2 : Nat)) * ((r : Int) ^ (2 : Nat)) -
               (r : Int) ^ (4 : Nat)) := by
        simp [nat_cast_mul, Int.pow_succ]; grind
      exact int_sq_mod3_zero (by rw [← heq, hfac3]; omega)
    obtain ⟨m1, hm1⟩ : ∃ m1 : Int, M = 3 * m1 := ⟨M / 3, by omega⟩
    have hr4_3 : (r ^ 4) % 3 = 0 := by
      have hr4_int : ((r ^ 4 : Nat) : Int) =
          3 * (9 * ((s1 : Int) ^ (4 : Nat)) +
               6 * σ * ((s1 : Int) ^ (2 : Nat)) * ((r : Int) ^ (2 : Nat)) -
               m1 * m1) := by
        rw [nat_cast_pow]; rw [hm1] at heq
        simp [nat_cast_mul, Int.pow_succ] at heq ⊢; grind
      omega
    have h3r : 3 ∣ r := nat_prime_dvd_pow nat_prime_three 4 ⟨(r ^ 4) / 3, by omega⟩
    exact nat_not_common_prime hcop nat_prime_three ⟨s1, rfl⟩ h3r
  have hs_odd : s % 2 = 1 := by
    by_contra hse
    have hr_odd : r % 2 = 1 := by
      by_contra hre
      exact nat_not_common_prime hcop nat_prime_two ⟨s / 2, by omega⟩ ⟨r / 2, by omega⟩
    obtain ⟨s1, rfl⟩ : ∃ s1, s = 2 * s1 := ⟨s / 2, by omega⟩
    have hr4_8 := nat_odd_pow4_mod8 hr_odd
    have hlhs8 : (M * M) % 8 = 5 := by
      have hfac8 : ((2 * s1 : Nat) : Int) ^ (4 : Nat) +
          6 * σ * (((2 * s1 : Nat) : Int) ^ (2 : Nat)) * ((r : Int) ^ (2 : Nat)) -
          3 * ((r : Int) ^ (4 : Nat)) =
          8 * (2 * ((s1 : Int) ^ (4 : Nat)) +
               3 * σ * ((s1 : Int) ^ (2 : Nat)) * ((r : Int) ^ (2 : Nat))) -
          3 * ((r ^ 4 : Nat) : Int) := by
        rw [nat_cast_pow r 4]; simp [nat_cast_mul, Int.pow_succ]; grind
      rw [← heq, hfac8]; omega
    exact int_sq_mod8_ne_five M hlhs8
  let Mn : Int := (M.natAbs : Int)
  have hMM : Mn * Mn = M * M := int_natAbs_sq M
  have hMn_nn : 0 ≤ Mn := by dsimp [Mn]; omega
  let K : Int := ((s * s : Nat) : Int) + 3 * σ * ((r * r : Nat) : Int)
  have hK_sq : K * K - Mn * Mn = 12 * ((r : Int) ^ (4 : Nat)) := by
    rw [hMM, ← heq]; dsimp [K]; simp [nat_cast_mul, Int.pow_succ]; grind
  have hK_pos : 0 < K := by
    change 0 < ((s * s : Nat) : Int) + 3 * σ * ((r * r : Nat) : Int)
    rcases hσ with hσ1 | hσm1
    · rw [hσ1]; have : 1 ≤ s * s := Nat.mul_le_mul hs1 hs1; omega
    · rw [hσm1] at heq ⊢
      by_contra hle
      have hs2_le : s * s ≤ 3 * (r * r) := by omega
      have hs4_le : (s * s) * (s * s) ≤ (3 * (r * r)) * (s * s) :=
        Nat.mul_le_mul_right (s * s) hs2_le
      have hr4_pos : 1 ≤ r ^ 4 := Nat.pow_pos hr1
      have hneg : (s : Int) ^ (4 : Nat) + 6 * (-1) * ((s : Int) ^ (2 : Nat)) * ((r : Int) ^ (2 : Nat)) -
          3 * ((r : Int) ^ (4 : Nat)) < 0 := by
        have h1 : (s : Int) * (s : Int) * (s : Int) * (s : Int) ≤
            3 * ((r : Int) * (r : Int)) * ((s : Int) * (s : Int)) := by
          have hc : (((s * s) * (s * s) : Nat) : Int) ≤ (((3 * (r * r)) * (s * s) : Nat) : Int) := by omega
          rw [nat_cast_mul, nat_cast_mul, nat_cast_mul, nat_cast_mul, nat_cast_mul] at hc; grind
        have h2 : 0 < (r : Int) * (r : Int) * (r : Int) * (r : Int) := by
          have hc : (0 : Int) < ((r ^ 4 : Nat) : Int) := by omega
          rw [nat_cast_pow] at hc; simpa [Int.pow_succ] using hc
        have h3 : 0 ≤ ((r : Int) * (r : Int)) * ((s : Int) * (s : Int)) :=
          Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
        simp [Int.pow_succ]; grind
      rw [heq] at hneg; have := int_sq_nonneg M; omega
  have hK_gt_Mn : Mn < K := by
    by_contra hle
    have hsq_le : K * K ≤ Mn * Mn := Int.mul_le_mul (by omega) (by omega) (by omega) hMn_nn
    have hr4_pos : 0 < (r : Int) ^ (4 : Nat) := int_pow_pos (by omega) 4
    omega
  have hKM_even : (K + Mn) % 2 = 0 ∧ (K - Mn) % 2 = 0 := by
    have hprod_ev : ((K - Mn) * (K + Mn)) % 2 = 0 := by
      have : (K - Mn) * (K + Mn) = K * K - Mn * Mn := by grind
      rw [this, hK_sq]; omega
    have hm := Int.mul_emod (K - Mn) (K + Mn) 2
    have hsame : (K + Mn) % 2 = (K - Mn) % 2 := by omega
    have h01 : (K - Mn) % 2 = 0 ∨ (K - Mn) % 2 = 1 := by
      have := Int.emod_nonneg (K - Mn) (by decide : (2 : Int) ≠ 0)
      have := Int.emod_lt_of_pos (K - Mn) (by decide : (0 : Int) < 2)
      omega
    rcases h01 with h0 | h1
    · exact ⟨by omega, h0⟩
    · rw [hsame, h1] at hm; omega
  obtain ⟨Un, h2U_int⟩ : ∃ Un : Nat, 2 * (Un : Int) = K + Mn :=
    ⟨((K + Mn) / 2).toNat, by omega⟩
  obtain ⟨Vn, h2V_int⟩ : ∃ Vn : Nat, 2 * (Vn : Int) = K - Mn :=
    ⟨((K - Mn) / 2).toNat, by omega⟩
  have hUV_sum_int : ((Un + Vn : Nat) : Int) = K := by rw [nat_cast_add]; omega
  have hUV_prod : Un * Vn = 3 * (r ^ 4) := by
    have hint : 4 * ((Un * Vn : Nat) : Int) = ((4 * (3 * (r ^ 4)) : Nat) : Int) := by
      rw [nat_cast_mul Un Vn, nat_cast_mul 4, nat_cast_mul 3, nat_cast_pow r 4]
      have h4 : 4 * ((Un : Int) * (Vn : Int)) = (2 * (Un : Int)) * (2 * (Vn : Int)) := by grind
      rw [h4, h2U_int, h2V_int]
      have hdiff : (K + Mn) * (K - Mn) = K * K - Mn * Mn := by grind
      rw [hdiff, hK_sq]; omega
    omega
  have hcop_UV : Nat.Coprime Un Vn := by
    apply nat_coprime_of_no_common_prime
    intro p hp hpU hpV
    have hp_sum : p ∣ Un + Vn := Nat.dvd_add hpU hpV
    have hp_3r4 : p ∣ 3 * (r ^ 4) := by rw [← hUV_prod]; exact Nat.dvd_mul_right_of_dvd hpU Vn
    rcases nat_prime_dvd_mul hp hp_3r4 with hp3 | hpr4
    · rcases nat_prime_three.2 p hp3 with h1 | rfl
      · have := hp.1; omega
      · rcases hp_sum with ⟨k, hk⟩
        have hk_int : ((3 * k : Nat) : Int) = ((s * s : Nat) : Int) + 3 * (σ * ((r * r : Nat) : Int)) := by
          have h1 : ((Un + Vn : Nat) : Int) = ((s * s : Nat) : Int) + 3 * σ * ((r * r : Nat) : Int) := hUV_sum_int
          rw [hk, Int.mul_assoc 3 σ] at h1; exact h1
        rw [nat_cast_mul] at hk_int
        exact hs_not3 (nat_mod_zero_of_dvd (dvd_three_of_sq_mod3_zero (by omega)))
    · have hpr : p ∣ r := nat_prime_dvd_pow hp 4 hpr4
      rcases hp_sum with ⟨k, hk⟩; rcases hpr with ⟨kr, rfl⟩
      rw [hk] at hUV_sum_int; dsimp [K] at hUV_sum_int
      have hp_s2 : (p : Int) ∣ ((s * s : Nat) : Int) :=
        ⟨(k : Int) - 3 * σ * ((p * kr * kr : Nat) : Int), by simp [nat_cast_mul] at hUV_sum_int ⊢; grind⟩
      exact nat_not_common_prime hcop hp (nat_prime_dvd_sq hp (int_dvd_iff_natAbs.mp hp_s2)) ⟨kr, rfl⟩
  have h3_UV : 3 ∣ Un * Vn := ⟨r ^ 4, hUV_prod⟩
  have finish_branch : ∀ (P Q : Nat),
      Nat.Coprime P Q → P * Q = r ^ 4 → Q % 3 ≠ 0 → 3 * P + Q = Un + Vn →
      ∃ (A' B' : Nat) (C' : Int),
        1 ≤ A' ∧ 1 ≤ B' ∧ Nat.Coprime A' B' ∧ A' % 3 ≠ 0 ∧ A' * B' = r ∧
        (A' : Int) ^ (4 : Nat) - 3 * σ * ((A' : Int) ^ (2 : Nat)) * ((B' : Int) ^ (2 : Nat)) +
          3 * ((B' : Int) ^ (4 : Nat)) = C' * C' := by
    intro P Q hcopPQ hPQ hQ3 hsumPQ
    obtain ⟨a, b, rfl, rfl⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 4) hcopPQ hPQ
    have hab_r : b * a = r :=
      nat_eq_of_pow_eq (by decide : 1 ≤ 4) (by rw [Nat.mul_comm b a, Nat.mul_pow, hPQ])
    have hr_ba_pos : 1 ≤ b * a := by rw [hab_r]; exact hr1
    have hb_pos : 1 ≤ b := pos_of_mul_pos_left hr_ba_pos
    have ha_pos : 1 ≤ a := pos_of_mul_pos_right hr_ba_pos
    have hb_not3 : b % 3 ≠ 0 := by
      intro hb0; obtain ⟨k, rfl⟩ : ∃ k, b = 3 * k := ⟨b / 3, by omega⟩
      have hfac3 : (3 * k) ^ 4 = 3 * (27 * (k ^ 4)) := by simp [Nat.pow_succ]; grind
      rw [hfac3] at hQ3; omega
    have hcop_ba : Nat.Coprime b a := by
      apply nat_coprime_of_no_common_prime
      intro p hp hpb hpa
      have hpb4 : p ∣ b ^ 4 := by rcases hpb with ⟨k, rfl⟩; exact ⟨k * ((p * k) ^ 3), by simp [Nat.pow_succ]; grind⟩
      have hpa4 : p ∣ a ^ 4 := by rcases hpa with ⟨k, rfl⟩; exact ⟨k * ((p * k) ^ 3), by simp [Nat.pow_succ]; grind⟩
      exact nat_not_common_prime hcopPQ hp hpa4 hpb4
    refine ⟨b, a, (s : Int), hb_pos, ha_pos, hcop_ba, hb_not3, hab_r, ?_⟩
    have hsum_int : ((3 * (a ^ 4) + b ^ 4 : Nat) : Int) =
        ((s * s : Nat) : Int) + 3 * σ * ((r * r : Nat) : Int) := by
      rw [hsumPQ]; exact hUV_sum_int
    rw [← hab_r, nat_cast_add, nat_cast_mul, nat_cast_pow, nat_cast_pow,
        nat_cast_mul s s, nat_cast_mul (b * a) (b * a), nat_cast_mul b a] at hsum_int
    simp [Int.pow_succ] at hsum_int ⊢; grind
  rcases nat_prime_dvd_mul nat_prime_three h3_UV with ⟨U1, rfl⟩ | ⟨V1, rfl⟩
  · have hV3 : Vn % 3 ≠ 0 := fun hv0 =>
      nat_not_common_prime hcop_UV nat_prime_three ⟨U1, rfl⟩ ⟨Vn / 3, by omega⟩
    have hcop1 : Nat.Coprime U1 Vn :=
      Nat.Coprime.coprime_dvd_left (dvd_mul_right_nat 3 U1) hcop_UV
    have hprod1 : U1 * Vn = r ^ 4 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by rw [← Nat.mul_assoc]; exact hUV_prod)
    exact finish_branch U1 Vn hcop1 hprod1 hV3 rfl
  · have hU3 : Un % 3 ≠ 0 := fun hu0 =>
      nat_not_common_prime hcop_UV nat_prime_three ⟨Un / 3, by omega⟩ ⟨V1, rfl⟩
    have hcop1 : Nat.Coprime V1 Un :=
      Nat.Coprime.symm (Nat.Coprime.coprime_dvd_right (dvd_mul_right_nat 3 V1) hcop_UV)
    have hprod1 : V1 * Un = r ^ 4 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by
        have : 3 * (V1 * Un) = Un * (3 * V1) := by grind
        rw [this]; exact hUV_prod)
    exact finish_branch V1 Un hcop1 hprod1 hU3 (by omega)

theorem euler_quartic_q1_unique :
    ∀ {σ : Int} {A B : Nat} {C : Int},
      IsSign σ → 1 ≤ A → 1 ≤ B → Nat.Coprime A B → A % 3 ≠ 0 →
      (A : Int) ^ (4 : Nat) - 3 * σ * ((A : Int) ^ (2 : Nat)) * ((B : Int) ^ (2 : Nat)) +
        3 * ((B : Int) ^ (4 : Nat)) = C * C →
      σ = 1 ∧ A = 1 ∧ B = 1 := by
  have wf : ∀ n : Nat, ∀ (σ : Int) (A B : Nat) (C : Int),
      A * B = n → IsSign σ → 1 ≤ A → 1 ≤ B → Nat.Coprime A B → A % 3 ≠ 0 →
      (A : Int) ^ (4 : Nat) - 3 * σ * ((A : Int) ^ (2 : Nat)) * ((B : Int) ^ (2 : Nat)) +
        3 * ((B : Int) ^ (4 : Nat)) = C * C →
      σ = 1 ∧ A = 1 ∧ B = 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro σ A B C hABn hσ hA1 hB1 hcop hA3 heq
      let Ai : Int := (A : Int)
      let Bi : Int := (B : Int)
      let Z : E3 := ⟨Ai * Ai - σ * (Bi * Bi), σ * (Bi * Bi)⟩
      have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> rfl
      have hnormZ : E3.norm Z = C * C := by
        rw [← heq]; dsimp [Z, Ai, Bi]; unfold E3.norm; simp [Int.pow_succ]; grind
      have hZ_prod : Z * E3.conj Z = (1 : E3) * ((E3.ofInt C) ^ (2 : Nat)) := by
        rw [E3.mul_conj, hnormZ, E3.one_mul, E3.pow_two, ← E3.ofInt_mul]
      have hZ_nd_rho : ¬(E3.DvdE E3.rho Z) := by
        rw [E3.rho_dvd_iff]; dsimp [Z, Ai, Bi]
        have hsum : ((A : Int) * (A : Int) - σ * ((B : Int) * (B : Int))) +
            σ * ((B : Int) * (B : Int)) = ((A * A : Nat) : Int) := by
          rw [nat_cast_mul]; omega
        rw [hsum]
        rcases nat_sq_mod3 A with h0 | h1
        · exfalso; exact hA3 (nat_mod_zero_of_dvd (dvd_three_of_sq_mod3_zero h0))
        · omega
      have hcop_Z : E3.IsCoprimeE Z (E3.conj Z) := by
        rw [E3.isCoprimeE_iff_no_common_nonunit]
        intro d hdZ hdZc
        by_contra hdnu
        have hd0 : d ≠ 0 := fun h0 => hZ_nd_rho (by
          rcases hdZ with ⟨c, hc⟩; rw [hc, h0, E3.zero_mul]; exact E3.dvdE_zero E3.rho)
        obtain ⟨π, hπ, hπd⟩ := E3.exists_primeE_dvd hd0 hdnu
        have hπZ := E3.dvdE_trans hπd hdZ
        have hπZc := E3.dvdE_trans hπd hdZc
        have hnot_π_rho : ¬(E3.DvdE π E3.rho) := by
          intro ⟨cr, hcr⟩
          have hn3 : 3 = E3.norm π * E3.norm cr := by
            have := congrArg E3.norm hcr; rw [E3.norm_rho, E3.norm_mul] at this; exact this
          have hnπ : 3 ≤ E3.norm π := E3.norm_ge_three_of_nonunit hπ.1 hπ.2.1
          have hcr0 : cr ≠ 0 := fun h0 => by rw [h0, E3.mul_zero] at hcr; revert hcr; decide
          have hncr_pos : 1 ≤ E3.norm cr := E3.norm_pos hcr0
          have hncr1 : E3.norm cr = 1 := by
            by_cases h2 : 2 ≤ E3.norm cr
            · have := Int.mul_le_mul hnπ h2 (by decide) (by omega); omega
            · omega
          rcases (E3.isUnitE_iff_norm_eq_one cr).mpr hncr1 with ⟨cinv, hcinv⟩
          have hrπ : E3.DvdE E3.rho π := ⟨cinv, by rw [hcr, E3.mul_assoc, hcinv, E3.mul_one]⟩
          exact hZ_nd_rho (E3.dvdE_trans hrπ hπZ)
        have hlinB : Z - E3.conj Z = E3.ofInt (σ * (Bi * Bi)) * E3.rho := by
          dsimp [Z, E3.rho]; apply E3.ext <;> simp <;> grind
        have hlinA : (E3.omega2 - 1) * Z + (1 - E3.omega) * E3.conj Z = E3.ofInt (-(Ai * Ai)) * E3.rho := by
          dsimp [Z, E3.rho, E3.omega, E3.omega2]; apply E3.ext <;> simp <;> grind
        have hπ_B : E3.DvdE π (E3.ofInt (Bi * Bi)) := by
          have h1 : E3.DvdE π (E3.ofInt (σ * (Bi * Bi)) * E3.rho) := by
            rw [← hlinB]; exact E3.dvdE_sub hπZ hπZc
          rcases hπ.2.2 _ _ h1 with hBσ | hr
          · refine E3.dvdE_trans hBσ ⟨E3.ofInt σ, ?_⟩; rw [← E3.ofInt_mul]; congr 1; grind
          · exact absurd hr hnot_π_rho
        have hπ_A : E3.DvdE π (E3.ofInt (Ai * Ai)) := by
          have h1 : E3.DvdE π (E3.ofInt (-(Ai * Ai)) * E3.rho) := by
            rw [← hlinA]
            exact E3.dvdE_add (E3.dvdE_mul_left (E3.omega2 - 1) hπZ)
                              (E3.dvdE_mul_left (1 - E3.omega) hπZc)
          rcases hπ.2.2 _ _ h1 with hAm | hr
          · exact E3.dvdE_trans hAm ⟨E3.ofInt (-1), by rw [← E3.ofInt_mul]; congr 1; omega⟩
          · exact absurd hr hnot_π_rho
        have hcop_sq : Nat.Coprime (A * A) (B * B) :=
          Nat.Coprime.mul_left (Nat.Coprime.mul_right hcop hcop) (Nat.Coprime.mul_right hcop hcop)
        obtain ⟨u_int, v_int, huv⟩ := int_bezout_of_nat_coprime (B * B) (A * A) hcop_sq
        have hAA : E3.ofInt (Ai * Ai) = E3.ofInt ((A * A : Nat) : Int) := rfl
        have hBB : E3.ofInt (Bi * Bi) = E3.ofInt ((B * B : Nat) : Int) := rfl
        rw [hAA] at hπ_A; rw [hBB] at hπ_B
        have hπ_one : E3.DvdE π (1 : E3) := by
          have := E3.dvdE_add (E3.dvdE_mul_left (E3.ofInt u_int) hπ_A)
                              (E3.dvdE_mul_left (E3.ofInt v_int) hπ_B)
          rw [← E3.ofInt_mul, ← E3.ofInt_mul, ← E3.ofInt_add, huv] at this
          exact this
        rcases hπ_one with ⟨winv, hwinv⟩
        exact hπ.2.1 ⟨winv, hwinv.symm⟩
      obtain ⟨u1, W0, _, _, hu1, _, hZ_W0, _⟩ :=
        E3.coprimeE_mul_eq_unit_mul_pow (by decide : 1 ≤ 2) hcop_Z ⟨1, E3.one_mul 1⟩ hZ_prod
      obtain ⟨vu, _, hvu_cases⟩ := E3.unit_eq_pm_sq hu1
      have hZ_sq : ∃ W : E3, Z = W ^ (2 : Nat) := by
        rcases hvu_cases with rfl | rfl
        · exact ⟨vu * W0, by rw [hZ_W0, ← E3.mul_pow]⟩
        · exfalso
          obtain ⟨W1, hW1_def⟩ : ∃ W1 : E3, W1 = vu * W0 := ⟨_, rfl⟩
          have hneg : Z = -(W1 * W1) := by
            rw [hZ_W0, E3.neg_mul, ← E3.mul_pow, ← hW1_def, E3.pow_two]
          have hre : (A : Int) * (A : Int) - σ * ((B : Int) * (B : Int)) = -(W1.re * W1.re - W1.im * W1.im) :=
            congrArg E3.re hneg
          have him : σ * ((B : Int) * (B : Int)) = -(W1.re * W1.im + W1.im * W1.re - W1.im * W1.im) :=
            congrArg E3.im hneg
          have hmod3 : ((A * A : Nat) : Int) + (W1.re + W1.im) * (W1.re + W1.im) =
              3 * (W1.im * W1.im) := by
            rw [nat_cast_mul]; grind
          have hA2_3 : (A * A) % 3 = 1 := by
            rcases nat_sq_mod3 A with h0 | h1
            · exfalso; exact hA3 (nat_mod_zero_of_dvd (dvd_three_of_sq_mod3_zero h0))
            · exact h1
          let t3 := (W1.re + W1.im) % 3
          have ht0 : 0 ≤ t3 ∧ t3 < 3 :=
            ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
          have htm := Int.mul_emod (W1.re + W1.im) (W1.re + W1.im) 3
          change _ = (t3 * t3) % 3 at htm
          have htc : t3 = 0 ∨ t3 = 1 ∨ t3 = 2 := by omega
          rcases htc with h | h | h <;> rw [h] at htm <;> omega
      rcases hZ_sq with ⟨W_raw, hZW_raw⟩
      have hexW : ∃ W : E3, Z = W ^ (2 : Nat) ∧ 0 ≤ W.im := by
        by_cases hw : 0 ≤ W_raw.im
        · exact ⟨W_raw, hZW_raw, hw⟩
        · refine ⟨-W_raw, ?_, by simp; omega⟩
          rw [E3.pow_two] at hZW_raw; rw [E3.pow_two, hZW_raw]
          apply E3.ext <;> simp <;> grind
      rcases hexW with ⟨W, hZW, hW_im_nn⟩
      let x : Int := W.re
      obtain ⟨yn, hy_eq⟩ : ∃ yn : Nat, W.im = (yn : Int) := ⟨W.im.toNat, by omega⟩
      have hZW2 : Z = W * W := by rw [← E3.pow_two]; exact hZW
      have hB_im : σ * (Bi * Bi) = W.im * (2 * x - W.im) := by
        have him : σ * (Bi * Bi) = W.re * W.im + W.im * W.re - W.im * W.im := congrArg E3.im hZW2
        dsimp only [x]; grind
      have hA_sum : Ai * Ai = (x + W.im) * (x + W.im) - 3 * (W.im * W.im) := by
        have hre : Ai * Ai - σ * (Bi * Bi) = W.re * W.re - W.im * W.im := congrArg E3.re hZW2
        have him : σ * (Bi * Bi) = W.re * W.im + W.im * W.re - W.im * W.im := congrArg E3.im hZW2
        dsimp only [x]; grind
      have hyn_pos : 1 ≤ yn := by
        by_contra h0
        have hz : yn = 0 := by omega
        rw [hy_eq, hz] at hB_im; simp at hB_im
        have hBi_pos : 0 < Bi * Bi := Int.mul_pos (by dsimp [Bi]; omega) (by dsimp [Bi]; omega)
        rcases hσ with rfl | rfl <;> omega
      have hcop_xy : Nat.Coprime x.natAbs yn := by
        apply nat_coprime_of_no_common_prime
        intro p hp hpx hpy
        obtain ⟨kx, hkx⟩ := int_dvd_iff_natAbs.mpr hpx
        obtain ⟨ky, hky⟩ : (p : Int) ∣ W.im := by
          rcases hpy with ⟨k, hk⟩; rw [hy_eq, hk, nat_cast_mul]; exact ⟨(k : Int), rfl⟩
        have hp_A2 : p ∣ A * A := by
          have hint : (p : Int) ∣ ((A * A : Nat) : Int) := by
            rw [nat_cast_mul]; change (p : Int) ∣ Ai * Ai; rw [hA_sum, hkx, hky]
            exact ⟨(p : Int) * ((kx + ky) * (kx + ky) - 3 * (ky * ky)), by grind⟩
          exact int_dvd_iff_natAbs.mp hint
        have hp_B2 : p ∣ B * B := by
          have hint : (p : Int) ∣ ((B * B : Nat) : Int) := by
            rw [nat_cast_mul]
            have hBB : Bi * Bi = σ * (σ * (Bi * Bi)) := by rw [← Int.mul_assoc, hσ2, Int.one_mul]
            change (p : Int) ∣ Bi * Bi; rw [hBB, hB_im, hkx, hky]
            exact ⟨σ * ky * (2 * (p : Int) * kx - (p : Int) * ky), by grind⟩
          exact int_dvd_iff_natAbs.mp hint
        exact nat_not_common_prime hcop hp (nat_prime_dvd_sq hp hp_A2) (nat_prime_dvd_sq hp hp_B2)
      by_cases hyn_odd : yn % 2 = 1
      · let zn_int : Int := σ * (2 * x - W.im)
        have hzn_prod_int : (yn : Int) * zn_int = ((B * B : Nat) : Int) := by
          rw [nat_cast_mul, ← hy_eq]; dsimp [zn_int, Bi] at hB_im ⊢
          have h1 : W.im * (σ * (2 * x - W.im)) = σ * (W.im * (2 * x - W.im)) := by grind
          rw [h1, ← hB_im, ← Int.mul_assoc, hσ2, Int.one_mul]
        have hzn_pos : 0 < zn_int := by
          have hBB_pos : 0 < ((B * B : Nat) : Int) := by have := Nat.mul_le_mul hB1 hB1; omega
          by_contra hle
          have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ (yn : Int)) (by omega : zn_int ≤ 0)
          omega
        obtain ⟨zn, hzn_eq⟩ : ∃ zn : Nat, zn_int = (zn : Int) := ⟨zn_int.toNat, by omega⟩
        have hprod_B2 : yn * zn = B ^ 2 := by
          rw [hzn_eq, ← nat_cast_mul] at hzn_prod_int
          have hb2 : B ^ 2 = B * B := by simp [Nat.pow_succ]
          rw [hb2]; omega
        have hcop_yz : Nat.Coprime yn zn := by
          apply nat_coprime_of_no_common_prime
          intro p hp hpy hpz
          have hp_2x : (p : Int) ∣ 2 * x := by
            rcases hpy with ⟨ky, hky⟩; rcases hpz with ⟨kz, hkz⟩
            have h1 : 2 * x = σ * zn_int + W.im := by
              dsimp [zn_int]; rw [← Int.mul_assoc, hσ2, Int.one_mul]; omega
            rw [h1, hzn_eq, hy_eq, hky, hkz, nat_cast_mul, nat_cast_mul]
            exact ⟨σ * (kz : Int) + (ky : Int), by grind⟩
          have hp_2x_nat : p ∣ 2 * x.natAbs := by
            have h := int_dvd_iff_natAbs.mp hp_2x; rwa [Int.natAbs_mul] at h
          rcases nat_prime_dvd_mul hp hp_2x_nat with hp2 | hpx
          · rcases nat_prime_two.2 p hp2 with h1 | rfl
            · have := hp.1; omega
            · rcases hpy with ⟨c, hc⟩; omega
          · exact nat_not_common_prime (Nat.Coprime.symm hcop_xy) hp hpy hpx
        obtain ⟨r, s, hr_eq, hs_eq⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_yz hprod_B2
        have hrs_B : r * s = B :=
          nat_eq_of_pow_eq (by decide : 1 ≤ 2) (by rw [Nat.mul_pow, ← hr_eq, ← hs_eq, hprod_B2])
        have hB_rs_pos : 1 ≤ r * s := by rw [hrs_B]; exact hB1
        have hr1 : 1 ≤ r := pos_of_mul_pos_left hB_rs_pos
        have hs1 : 1 ≤ s := pos_of_mul_pos_right hB_rs_pos
        have hcop_sr : Nat.Coprime s r := by
          apply nat_coprime_of_no_common_prime
          intro p hp hps hpr
          have hpr2 : p ∣ yn := by rw [hr_eq]; rcases hpr with ⟨k, rfl⟩; exact ⟨p * k * k, by simp [Nat.pow_succ]; grind⟩
          have hps2 : p ∣ zn := by rw [hs_eq]; rcases hps with ⟨k, rfl⟩; exact ⟨p * k * k, by simp [Nat.pow_succ]; grind⟩
          exact nat_not_common_prime hcop_yz hp hpr2 hps2
        have hQ2 : (s : Int) ^ (4 : Nat) + 6 * σ * ((s : Int) ^ (2 : Nat)) * ((r : Int) ^ (2 : Nat)) -
            3 * ((r : Int) ^ (4 : Nat)) = (2 * Ai) * (2 * Ai) := by
          have h2x_eq : 2 * x = ((r * r : Nat) : Int) + σ * ((s * s : Nat) : Int) := by
            have h1 : 2 * x = W.im + σ * zn_int := by
              dsimp [zn_int]; rw [← Int.mul_assoc, hσ2, Int.one_mul]; omega
            rw [h1, hy_eq, hzn_eq, hr_eq, hs_eq]; simp [Nat.pow_succ]
          have hy_r2 : W.im = ((r * r : Nat) : Int) := by rw [hy_eq, hr_eq]; simp [Nat.pow_succ]
          have h4A : (2 * Ai) * (2 * Ai) = (2 * x + 2 * W.im) * (2 * x + 2 * W.im) - 12 * (W.im * W.im) := by
            have : (2 * Ai) * (2 * Ai) = 4 * (Ai * Ai) := by grind
            rw [this, hA_sum]; grind
          rw [h4A, h2x_eq, hy_r2]; simp [nat_cast_mul, Int.pow_succ]; grind
        obtain ⟨A', B', C', hA'1, hB'1, hcop', hA'3, hA'B'_r, hQ1'⟩ :=
          q2_to_q1_step hσ hs1 hr1 hcop_sr hQ2
        by_cases hfixed : A = 1 ∧ s = 1
        · rcases hfixed with ⟨hA_eq1, hs_eq1⟩
          have hAi1 : Ai = 1 := by dsimp [Ai]; rw [hA_eq1]; rfl
          rw [hAi1, hs_eq1] at hQ2; rw [hs_eq1, Nat.mul_one] at hrs_B
          rcases hσ with rfl | rfl
          · have hB_eq1 : B = 1 := by
              rw [← hrs_B]
              by_cases hr2 : 2 ≤ r
              · have hr2_4 : 4 ≤ r * r := Nat.mul_le_mul hr2 hr2
                have hri : (4 : Int) ≤ (r : Int) * (r : Int) := by
                  have hc : (4 : Int) ≤ ((r * r : Nat) : Int) := by omega
                  rwa [nat_cast_mul] at hc
                have hmul := Int.mul_le_mul_of_nonneg_left hri (int_sq_nonneg (r : Int))
                simp [Int.pow_succ] at hQ2; grind
              · omega
            exact ⟨rfl, hA_eq1, hB_eq1⟩
          · have hr1_int : (1 : Int) ≤ (r : Int) := by omega
            have hr2_1 : (1 : Int) ≤ (r : Int) * (r : Int) :=
              Int.mul_le_mul hr1_int hr1_int (by decide) (by omega)
            have hr4_nn : (0 : Int) ≤ ((r : Int) * (r : Int)) * ((r : Int) * (r : Int)) :=
              Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
            simp [Int.pow_succ] at hQ2; grind
        · have hlt_n : A' * B' < n := by
            rw [hA'B'_r, ← hABn, ← hrs_B]
            by_cases hA_gt1 : 2 ≤ A
            · have hrs_pos : 1 ≤ r * s := Nat.mul_le_mul hr1 hs1
              have h1 : r ≤ r * s := Nat.le_mul_of_pos_right r hs1
              have h2 : 1 * (r * s) < A * (r * s) := Nat.mul_lt_mul_of_pos_right (by omega) hrs_pos
              omega
            · have hA_eq1 : A = 1 := by omega
              have hs_gt1 : 2 ≤ s := by omega
              rw [hA_eq1, Nat.one_mul]
              have : r * 1 < r * s := Nat.mul_lt_mul_of_pos_left (by omega) hr1
              omega
          obtain ⟨hσ1, hA'1_eq, hB'1_eq⟩ := ih (A' * B') hlt_n σ A' B' C' rfl hσ hA'1 hB'1 hcop' hA'3 hQ1'
          have hr_eq1 : r = 1 := by rw [← hA'B'_r, hA'1_eq, hB'1_eq]
          rw [hσ1, hr_eq1] at hQ2
          have h12 : (((s * s : Nat) : Int) + 3 - 2 * Ai) * (((s * s : Nat) : Int) + 3 + 2 * Ai) = 12 := by
            rw [nat_cast_mul]; simp [Int.pow_succ] at hQ2 ⊢; grind
          have hd2_ge6 : 6 ≤ ((s * s : Nat) : Int) + 3 + 2 * Ai := by
            have : 1 ≤ s * s := Nat.mul_le_mul hs1 hs1; dsimp [Ai]; omega
          have hd1_pos : 1 ≤ ((s * s : Nat) : Int) + 3 - 2 * Ai := by
            by_contra hle0
            have := Int.mul_nonpos_of_nonpos_of_nonneg
              (by omega : ((s * s : Nat) : Int) + 3 - 2 * Ai ≤ 0)
              (by omega : 0 ≤ ((s * s : Nat) : Int) + 3 + 2 * Ai)
            omega
          have hd1_le2 : ((s * s : Nat) : Int) + 3 - 2 * Ai ≤ 2 := by
            by_contra hgt2
            have := Int.mul_le_mul (by omega : 3 ≤ ((s * s : Nat) : Int) + 3 - 2 * Ai) hd2_ge6 (by decide) (by omega)
            omega
          have hd1_cases : ((s * s : Nat) : Int) + 3 - 2 * Ai = 1 ∨ ((s * s : Nat) : Int) + 3 - 2 * Ai = 2 := by omega
          rcases hd1_cases with hd1 | hd2
          · rw [hd1, Int.one_mul] at h12; omega
          · rw [hd2] at h12
            have hd2_6 : ((s * s : Nat) : Int) + 3 + 2 * Ai = 6 := by omega
            have hA_1 : A = 1 := by dsimp [Ai] at hd2 hd2_6; omega
            have hs_1 : s = 1 := by
              by_cases hs2 : 2 ≤ s
              · have := Nat.mul_le_mul hs2 hs2; omega
              · omega
            exact absurd ⟨hA_1, hs_1⟩ hfixed
      · obtain ⟨y1, hy1_2⟩ : ∃ y1, yn = 2 * y1 := ⟨yn / 2, by omega⟩
        have hy1_pos : 1 ≤ y1 := by omega
        have hB_even : B % 2 = 0 := by
          have h2_B2 : 2 ∣ B * B := by
            have hint : (((B * B : Nat) : Int)) % 2 = 0 := by
              rw [nat_cast_mul]
              have hBB : Bi * Bi = σ * (W.im * (2 * x - W.im)) := by
                rw [← hB_im, ← Int.mul_assoc, hσ2, Int.one_mul]
              change (Bi * Bi) % 2 = 0
              rw [hBB, hy_eq, hy1_2, nat_cast_mul]
              have hfac2 : σ * (((2 : Nat) : Int) * (y1 : Int) * (2 * x - ((2 : Nat) : Int) * (y1 : Int))) =
                  2 * (σ * (y1 : Int) * (2 * x - 2 * (y1 : Int))) := by
                change σ * ((2 * (y1 : Int)) * (2 * x - 2 * (y1 : Int))) = _; grind
              rw [hfac2]; omega
            exact ⟨(B * B) / 2, by omega⟩
          exact nat_mod_zero_of_dvd (nat_prime_dvd_sq nat_prime_two h2_B2)
        obtain ⟨B1, hB1_2⟩ : ∃ B1, B = 2 * B1 := ⟨B / 2, by omega⟩
        have hB1_pos : 1 ≤ B1 := by omega
        let zn_int : Int := σ * (x - (y1 : Int))
        have hprod_int : (y1 : Int) * zn_int = ((B1 * B1 : Nat) : Int) := by
          have h1 : 4 * ((y1 : Int) * zn_int) = σ * (σ * (Bi * Bi)) := by
            rw [hB_im, hy_eq, hy1_2, nat_cast_mul]; dsimp [zn_int]
            change 4 * ((y1 : Int) * (σ * (x - (y1 : Int)))) =
                σ * ((2 * (y1 : Int)) * (2 * x - 2 * (y1 : Int))); grind
          rw [← Int.mul_assoc σ σ, hσ2, Int.one_mul] at h1
          have hBi_4 : Bi * Bi = 4 * ((B1 * B1 : Nat) : Int) := by
            change (B : Int) * (B : Int) = 4 * ((B1 * B1 : Nat) : Int)
            rw [hB1_2, nat_cast_mul, nat_cast_mul]
            change (2 * (B1 : Int)) * (2 * (B1 : Int)) = 4 * ((B1 : Int) * (B1 : Int)); grind
          rw [hBi_4] at h1; omega
        have hzn_pos : 0 < zn_int := by
          have hB1_sq : 0 < ((B1 * B1 : Nat) : Int) := by have := Nat.mul_le_mul hB1_pos hB1_pos; omega
          by_contra hle
          have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ (y1 : Int)) (by omega : zn_int ≤ 0)
          omega
        obtain ⟨zn, hzn_eq⟩ : ∃ zn : Nat, zn_int = (zn : Int) := ⟨zn_int.toNat, by omega⟩
        have hprod_B1 : y1 * zn = B1 ^ 2 := by
          rw [hzn_eq, ← nat_cast_mul] at hprod_int
          have hb2 : B1 ^ 2 = B1 * B1 := by simp [Nat.pow_succ]
          rw [hb2]; omega
        have hcop_y1z : Nat.Coprime y1 zn := by
          apply nat_coprime_of_no_common_prime
          intro p hp hpy1 hpz
          have hpx_int : (p : Int) ∣ x := by
            rcases hpy1 with ⟨ky, hky⟩; rcases hpz with ⟨kz, hkz⟩
            have hx_eq : x = σ * zn_int + (y1 : Int) := by
              dsimp [zn_int]; rw [← Int.mul_assoc, hσ2, Int.one_mul]; omega
            rw [hx_eq, hzn_eq, hky, hkz, nat_cast_mul, nat_cast_mul]
            exact ⟨σ * (kz : Int) + (ky : Int), by grind⟩
          exact nat_not_common_prime hcop_xy hp (int_dvd_iff_natAbs.mp hpx_int)
            (by rw [hy1_2]; exact Nat.dvd_mul_left_of_dvd hpy1 2)
        obtain ⟨r, s, hr_eq, hs_eq⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_y1z hprod_B1
        have hrs_B1 : r * s = B1 :=
          nat_eq_of_pow_eq (by decide : 1 ≤ 2) (by rw [Nat.mul_pow, ← hr_eq, ← hs_eq, hprod_B1])
        have hB1_rs_pos : 1 ≤ r * s := by rw [hrs_B1]; exact hB1_pos
        have hr1 : 1 ≤ r := pos_of_mul_pos_left hB1_rs_pos
        have hs1 : 1 ≤ s := pos_of_mul_pos_right hB1_rs_pos
        have hcop_sr : Nat.Coprime s r := by
          apply nat_coprime_of_no_common_prime
          intro p hp hps hpr
          have hpr2 : p ∣ y1 := by rw [hr_eq]; rcases hpr with ⟨k, rfl⟩; exact ⟨p * k * k, by simp [Nat.pow_succ]; grind⟩
          have hps2 : p ∣ zn := by rw [hs_eq]; rcases hps with ⟨k, rfl⟩; exact ⟨p * k * k, by simp [Nat.pow_succ]; grind⟩
          exact nat_not_common_prime hcop_y1z hp hpr2 hps2
        have hQ2 : (s : Int) ^ (4 : Nat) + 6 * σ * ((s : Int) ^ (2 : Nat)) * ((r : Int) ^ (2 : Nat)) -
            3 * ((r : Int) ^ (4 : Nat)) = Ai * Ai := by
          have hx_eq : x = ((r * r : Nat) : Int) + σ * ((s * s : Nat) : Int) := by
            have h1 : x = (y1 : Int) + σ * zn_int := by
              dsimp [zn_int]; rw [← Int.mul_assoc, hσ2, Int.one_mul]; omega
            rw [h1, hzn_eq, hr_eq, hs_eq]; simp [Nat.pow_succ]
          have hy_2r2 : W.im = 2 * ((r * r : Nat) : Int) := by
            rw [hy_eq, hy1_2, hr_eq, nat_cast_mul]; simp [Nat.pow_succ]
          rw [hA_sum, hx_eq, hy_2r2]; simp [nat_cast_mul, Int.pow_succ]; grind
        obtain ⟨A', B', C', hA'1, hB'1, hcop', hA'3, hA'B'_r, hQ1'⟩ :=
          q2_to_q1_step hσ hs1 hr1 hcop_sr hQ2
        have hlt_n : A' * B' < n := by
          rw [hA'B'_r, ← hABn, hB1_2]
          have hr_le : r ≤ B1 := by rw [← hrs_B1]; exact Nat.le_mul_of_pos_right r hs1
          have : 1 * (2 * B1) ≤ A * (2 * B1) := Nat.mul_le_mul_right (2 * B1) hA1
          omega
        obtain ⟨hσ1, hA'1_eq, hB'1_eq⟩ :=
          ih (A' * B') hlt_n σ A' B' C' rfl hσ hA'1 hB'1 hcop' hA'3 hQ1'
        have hr_eq1 : r = 1 := by rw [← hA'B'_r, hA'1_eq, hB'1_eq]
        rw [hσ1, hr_eq1] at hQ2
        have h12 : (((s * s : Nat) : Int) + 3 - Ai) * (((s * s : Nat) : Int) + 3 + Ai) = 12 := by
          rw [nat_cast_mul]; simp [Int.pow_succ] at hQ2 ⊢; grind
        have hd2_ge5 : 5 ≤ ((s * s : Nat) : Int) + 3 + Ai := by
          have : 1 ≤ s * s := Nat.mul_le_mul hs1 hs1; dsimp [Ai]; omega
        have hd1_pos : 1 ≤ ((s * s : Nat) : Int) + 3 - Ai := by
          by_contra hle0
          have := Int.mul_nonpos_of_nonpos_of_nonneg
            (by omega : ((s * s : Nat) : Int) + 3 - Ai ≤ 0)
            (by omega : 0 ≤ ((s * s : Nat) : Int) + 3 + Ai)
          omega
        have hd1_le2 : ((s * s : Nat) : Int) + 3 - Ai ≤ 2 := by
          by_contra hgt2
          have := Int.mul_le_mul (by omega : 3 ≤ ((s * s : Nat) : Int) + 3 - Ai) hd2_ge5 (by decide) (by omega)
          omega
        have hd1_cases : ((s * s : Nat) : Int) + 3 - Ai = 1 ∨ ((s * s : Nat) : Int) + 3 - Ai = 2 := by omega
        rcases hd1_cases with hd1 | hd2
        · rw [hd1, Int.one_mul] at h12; omega
        · rw [hd2] at h12
          have hd2_6 : ((s * s : Nat) : Int) + 3 + Ai = 6 := by omega
          have hA_2 : A = 2 := by dsimp [Ai] at hd2 hd2_6; omega
          exfalso
          exact nat_not_common_prime hcop nat_prime_two
            (by rw [hA_2]; exact ⟨1, by omega⟩) (by rw [hB1_2]; exact ⟨B1, rfl⟩)
  exact fun {σ A B C} hσ hA hB hcop hA3 heq => wf (A * B) σ A B C rfl hσ hA hB hcop hA3 heq

/-- Complete classification of homogeneous points on `E_σ(ℚ): V² = U³ + σ Z⁶` (`Z ≥ 1`). -/
theorem homogeneous_euler_E_sigma :
    ∀ {σ U V : Int} {Z : Nat},
      IsSign σ → 1 ≤ Z →
      V * V = U * U * U + σ * ((Z : Int) ^ (6 : Nat)) →
      (σ = 1 ∧ (U = -((Z : Int) ^ (2 : Nat)) ∨ U = 0 ∨ U = 2 * ((Z : Int) ^ (2 : Nat)))) ∨
      (σ = -1 ∧ U = (Z : Int) ^ (2 : Nat)) := by
  intro σ U V Z
  induction Z using Nat.strongRecOn generalizing U V with
  | ind Z ih =>
    intro hσ hZ1 heq
    by_cases hcop : Nat.Coprime U.natAbs Z
    · let Zi : Int := (Z : Int)
      let pi : Int := U + σ * (Zi * Zi)
      have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> rfl
      have hfac : V * V = pi * (pi * pi - 3 * σ * pi * (Zi * Zi) + 3 * (Zi * Zi * Zi * Zi)) := by
        rw [heq]; dsimp [pi, Zi]; simp [Int.pow_succ]; grind
      by_cases hpi0 : pi = 0
      · dsimp [pi, Zi] at hpi0
        rcases hσ with rfl | rfl
        · left; refine ⟨rfl, .inl ?_⟩; simp [Int.pow_succ]; omega
        · right; refine ⟨rfl, ?_⟩; simp [Int.pow_succ]; omega
      · have hquad_pos : 0 < pi * pi - 3 * σ * pi * (Zi * Zi) + 3 * (Zi * Zi * Zi * Zi) := by
          have h4 : 4 * (pi * pi - 3 * σ * pi * (Zi * Zi) + 3 * (Zi * Zi * Zi * Zi)) =
              (2 * pi - 3 * σ * (Zi * Zi)) * (2 * pi - 3 * σ * (Zi * Zi)) +
              3 * ((Zi * Zi) * (Zi * Zi)) := by grind
          have h1 := int_sq_nonneg (2 * pi - 3 * σ * (Zi * Zi))
          have h2 : 0 < (Zi * Zi) * (Zi * Zi) :=
            Int.mul_pos (Int.mul_pos (by dsimp [Zi]; omega) (by dsimp [Zi]; omega))
                        (Int.mul_pos (by dsimp [Zi]; omega) (by dsimp [Zi]; omega))
          omega
        have hpi_pos : 0 < pi := by
          by_contra hle
          have := Int.mul_neg_of_neg_of_pos (by omega : pi < 0) hquad_pos
          have := int_sq_nonneg V; omega
        obtain ⟨pn, hpi_eq⟩ : ∃ pn : Nat, pi = (pn : Int) := ⟨pi.toNat, by omega⟩
        have hpn_pos : 1 ≤ pn := by omega
        obtain ⟨qn, hqn_eq⟩ : ∃ qn : Nat, (qn : Int) = pi * pi - 3 * σ * pi * (Zi * Zi) + 3 * (Zi * Zi * Zi * Zi) :=
          ⟨(pi * pi - 3 * σ * pi * (Zi * Zi) + 3 * (Zi * Zi * Zi * Zi)).toNat, by omega⟩
        obtain ⟨vn, hvn_def⟩ : ∃ vn : Nat, vn = V.natAbs := ⟨V.natAbs, rfl⟩
        have hvv_eq : V * V = ((vn * vn : Nat) : Int) := by
          rw [nat_cast_mul, hvn_def]; exact (int_natAbs_sq V).symm
        have hnat_prod : pn * qn = vn ^ 2 := by
          have hint : ((pn * qn : Nat) : Int) = ((vn * vn : Nat) : Int) := by
            rw [nat_cast_mul, ← hpi_eq, hqn_eq, ← hfac, hvv_eq]
          have hv2 : vn ^ 2 = vn * vn := by simp [Nat.pow_succ]
          rw [hv2]; omega
        have hcop_pZ : Nat.Coprime pn Z := by
          apply nat_coprime_of_no_common_prime
          intro p hp hpp hpZ
          have hpU_int : (p : Int) ∣ U := by
            rcases hpp with ⟨kp, hkp⟩; rcases hpZ with ⟨kZ, hkZ⟩
            have hU_eq : U = pi - σ * (Zi * Zi) := by dsimp [pi]; omega
            rw [hU_eq, hpi_eq, hkp]; dsimp [Zi]; rw [hkZ]
            exact ⟨(kp : Int) - σ * ((p * kZ * kZ : Nat) : Int), by simp [nat_cast_mul]; grind⟩
          exact nat_not_common_prime hcop hp (int_dvd_iff_natAbs.mp hpU_int) hpZ
        by_cases h3p : pn % 3 = 0
        · obtain ⟨p1, rfl⟩ : ∃ p1, pn = 3 * p1 := ⟨pn / 3, by omega⟩
          have hp1_pos : 1 ≤ p1 := by omega
          have hZ_not3 : Z % 3 ≠ 0 := fun hZ0 =>
            nat_not_common_prime hcop_pZ nat_prime_three ⟨p1, rfl⟩ ⟨Z / 3, by omega⟩
          have h3_vn : 3 ∣ vn := nat_prime_dvd_sq (w := vn) nat_prime_three ⟨p1 * qn, by
            have : vn * vn = vn ^ 2 := by simp [Nat.pow_succ]
            rw [this, ← hnat_prod]; grind⟩
          rcases h3_vn with ⟨v1, rfl⟩
          have h3_qn : p1 * qn = 3 * (v1 * v1) :=
            Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by
              have h9 : (3 * v1) ^ 2 = 3 * (3 * (v1 * v1)) := by simp [Nat.pow_succ]; grind
              rw [← Nat.mul_assoc, hnat_prod, h9])
          let q1_int : Int := 3 * ((p1 : Int) * (p1 : Int)) - 3 * σ * (p1 : Int) * (Zi * Zi) +
              (Zi * Zi * Zi * Zi)
          have h3q1 : (qn : Int) = 3 * q1_int := by
            rw [hqn_eq, hpi_eq, show q1_int = 3 * ((p1 : Int) * (p1 : Int)) - 3 * σ * (p1 : Int) * (Zi * Zi) + (Zi * Zi * Zi * Zi) from rfl, nat_cast_mul]
            grind
          obtain ⟨q1, hq1_eq⟩ : ∃ q1 : Nat, q1_int = (q1 : Int) := ⟨q1_int.toNat, by omega⟩
          have hqn_3q1 : qn = 3 * q1 := by omega
          have hprod1 : p1 * q1 = v1 ^ 2 := by
            rw [hqn_3q1] at h3_qn
            have hv2 : v1 ^ 2 = v1 * v1 := by simp [Nat.pow_succ]
            rw [hv2]
            exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by
              have : 3 * (p1 * q1) = p1 * (3 * q1) := by grind
              rw [this]; exact h3_qn)
          have hcop_p1q1 : Nat.Coprime p1 q1 := by
            apply nat_coprime_of_no_common_prime
            intro p hp hpp1 hpq1
            have hp_Z4 : (p : Int) ∣ ((Z ^ 4 : Nat) : Int) := by
              rw [nat_cast_pow]
              have hZi4_eq : (Z : Int) ^ (4 : Nat) = Zi * Zi * Zi * Zi := by dsimp [Zi]; simp [Int.pow_succ]
              rw [hZi4_eq]
              rcases hpp1 with ⟨kp, hkp⟩; rcases hpq1 with ⟨kq, hkq⟩
              have hZ4_eq : Zi * Zi * Zi * Zi = q1_int - 3 * ((p1 : Int) * (p1 : Int)) +
                  3 * σ * (p1 : Int) * (Zi * Zi) := by dsimp [q1_int]; omega
              rw [hZ4_eq, hq1_eq, hkq, hkp]
              exact ⟨(kq : Int) - 3 * ((p * kp * kp : Nat) : Int) + 3 * σ * (kp : Int) * (Zi * Zi), by
                simp [nat_cast_mul]; grind⟩
            exact nat_not_common_prime hcop_pZ hp (Nat.dvd_mul_left_of_dvd hpp1 3)
              (nat_prime_dvd_pow hp 4 (int_dvd_iff_natAbs.mp hp_Z4))
          obtain ⟨B, C_nat, hB_eq, hC_eq⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_p1q1 hprod1
          have hB1 : 1 ≤ B := pos_of_pow_pos (by decide : 1 ≤ 2) (by rw [← hB_eq]; exact hp1_pos)
          have hcop_ZB : Nat.Coprime Z B := by
            apply nat_coprime_of_no_common_prime
            intro p hp hpZ hpB
            have hpp1 : p ∣ p1 := by rw [hB_eq]; rcases hpB with ⟨k, rfl⟩; exact ⟨p * k * k, by simp [Nat.pow_succ]; grind⟩
            exact nat_not_common_prime hcop_pZ hp (Nat.dvd_mul_left_of_dvd hpp1 3) hpZ
          have hQ1 : (Z : Int) ^ (4 : Nat) - 3 * σ * ((Z : Int) ^ (2 : Nat)) * ((B : Int) ^ (2 : Nat)) +
              3 * ((B : Int) ^ (4 : Nat)) = (C_nat : Int) * (C_nat : Int) := by
            have h1 : ((C_nat * C_nat : Nat) : Int) = q1_int := by rw [hq1_eq, hC_eq]; simp [Nat.pow_succ]
            dsimp [q1_int, Zi] at h1; rw [hB_eq] at h1
            simp [Nat.pow_succ, Int.pow_succ, nat_cast_mul] at h1 ⊢; grind
          have ⟨hσ1, hZ_eq1, hB_eq1⟩ := euler_quartic_q1_unique hσ hZ1 hB1 hcop_ZB hZ_not3 hQ1
          have hpi_unfold : U + σ * ((Z : Int) * (Z : Int)) = ((3 * p1 : Nat) : Int) := hpi_eq
          rw [hB_eq1] at hB_eq
          have hp1_1 : p1 = 1 := by simpa using hB_eq
          rw [hσ1, hZ_eq1, hp1_1] at hpi_unfold
          rw [hσ1, hZ_eq1]; left; refine ⟨rfl, .inr (.inr ?_)⟩
          simp [Int.pow_succ] at hpi_unfold ⊢; omega
        · have hcop_pq : Nat.Coprime pn qn := by
            apply nat_coprime_of_no_common_prime
            intro p hp hpp hpq
            have hp_3Z4 : (p : Int) ∣ ((3 * (Z ^ 4) : Nat) : Int) := by
              rw [nat_cast_mul, nat_cast_pow]
              have hZi4_eq : ((3 : Nat) : Int) * ((Z : Int) ^ (4 : Nat)) = 3 * (Zi * Zi * Zi * Zi) := by
                dsimp [Zi]; simp [Int.pow_succ]
              rw [hZi4_eq]
              rcases hpp with ⟨kp, hkp⟩; rcases hpq with ⟨kq, hkq⟩
              have h3Z4 : 3 * (Zi * Zi * Zi * Zi) = (qn : Int) - pi * pi + 3 * σ * pi * (Zi * Zi) := by
                rw [hqn_eq]; omega
              rw [h3Z4, hpi_eq, hkp, hkq]
              exact ⟨(kq : Int) - ((p * kp * kp : Nat) : Int) + 3 * σ * (kp : Int) * (Zi * Zi), by
                simp [nat_cast_mul]; grind⟩
            rcases nat_prime_dvd_mul hp (int_dvd_iff_natAbs.mp hp_3Z4) with hp3 | hpZ4
            · rcases nat_prime_three.2 p hp3 with h1 | rfl
              · have := hp.1; omega
              · exact h3p (nat_mod_zero_of_dvd hpp)
            · exact nat_not_common_prime hcop_pZ hp hpp (nat_prime_dvd_pow hp 4 hpZ4)
          obtain ⟨A, C_nat, hA_eq, hC_eq⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_pq hnat_prod
          have hA1 : 1 ≤ A := pos_of_pow_pos (by decide : 1 ≤ 2) (by rw [← hA_eq]; exact hpn_pos)
          have hA_not3 : A % 3 ≠ 0 := by
            intro hA0; obtain ⟨k, rfl⟩ : ∃ k, A = 3 * k := ⟨A / 3, by omega⟩
            have hfac3 : (3 * k) ^ 2 = 3 * (3 * (k * k)) := by simp [Nat.pow_succ]; grind
            rw [hA_eq, hfac3] at h3p; omega
          have hcop_AZ : Nat.Coprime A Z := by
            apply nat_coprime_of_no_common_prime
            intro p hp hpA hpZ
            have hpp : p ∣ pn := by rw [hA_eq]; rcases hpA with ⟨k, rfl⟩; exact ⟨p * k * k, by simp [Nat.pow_succ]; grind⟩
            exact nat_not_common_prime hcop_pZ hp hpp hpZ
          have hQ1 : (A : Int) ^ (4 : Nat) - 3 * σ * ((A : Int) ^ (2 : Nat)) * ((Z : Int) ^ (2 : Nat)) +
              3 * ((Z : Int) ^ (4 : Nat)) = (C_nat : Int) * (C_nat : Int) := by
            have h1 : ((C_nat * C_nat : Nat) : Int) = (qn : Int) := by rw [hC_eq]; simp [Nat.pow_succ]
            rw [hqn_eq, hpi_eq, hA_eq] at h1; dsimp [Zi] at h1
            simp [Nat.pow_succ, Int.pow_succ, nat_cast_mul] at h1 ⊢; grind
          have ⟨hσ1, hA_eq1, hZ_eq1⟩ := euler_quartic_q1_unique hσ hA1 hZ1 hcop_AZ hA_not3 hQ1
          have hpi_unfold : U + σ * ((Z : Int) * (Z : Int)) = (pn : Int) := hpi_eq
          rw [hA_eq1] at hA_eq
          have hpn_1 : pn = 1 := by simpa using hA_eq
          rw [hσ1, hZ_eq1, hpn_1] at hpi_unfold
          left; refine ⟨hσ1, .inr (.inl ?_)⟩; omega
    · have hg2 : 2 ≤ Nat.gcd U.natAbs Z := by
        have := Nat.gcd_pos_of_pos_right U.natAbs hZ1
        unfold Nat.Coprime at hcop; omega
      obtain ⟨p, hp, hpg⟩ := exists_nat_prime_dvd hg2
      have hp_pos : 2 ≤ p := hp.1
      obtain ⟨Z1, hZ1_eq⟩ := Nat.dvd_trans hpg (Nat.gcd_dvd_right U.natAbs Z)
      have hZ1_pos : 1 ≤ Z1 := pos_of_mul_pos_right (by rw [← hZ1_eq]; exact hZ1)
      rw [hZ1_eq] at heq ⊢
      obtain ⟨U1, hU1⟩ := int_dvd_iff_natAbs.mpr (Nat.dvd_trans hpg (Nat.gcd_dvd_left U.natAbs Z))
      have hpi_nz : (p : Int) ≠ 0 := by omega
      have hpi2_nz : (p : Int) * (p : Int) ≠ 0 := by
        have := Int.mul_pos (by omega : (0 : Int) < (p : Int)) (by omega : (0 : Int) < (p : Int))
        omega
      have hV_p : (p : Int) ∣ V := int_prime_dvd_sq hp ⟨((p : Int) * (p : Int)) * (U1 * U1 * U1) +
          σ * ((p : Int) ^ (5 : Nat)) * ((Z1 : Int) ^ (6 : Nat)), by
        rw [heq, hU1, nat_cast_mul]; simp [Int.pow_succ]; grind⟩
      rcases hV_p with ⟨V1, rfl⟩
      have hstep1 : V1 * V1 = (p : Int) * (U1 * U1 * U1 + σ * ((p : Int) ^ (3 : Nat)) * ((Z1 : Int) ^ (6 : Nat))) := by
        have hdiff : ((p : Int) * (p : Int)) * (V1 * V1 - (p : Int) * (U1 * U1 * U1 +
            σ * ((p : Int) ^ (3 : Nat)) * ((Z1 : Int) ^ (6 : Nat)))) = 0 := by
          have heq' := heq; rw [hU1, nat_cast_mul] at heq'
          simp [Int.pow_succ] at heq' ⊢; grind
        rcases Int.mul_eq_zero.mp hdiff with hb | h0
        · exact absurd hb hpi2_nz
        · omega
      have hV1_p : (p : Int) ∣ V1 := int_prime_dvd_sq hp ⟨_, hstep1⟩
      rcases hV1_p with ⟨V2, rfl⟩
      have hstep2 : (p : Int) * (V2 * V2) = U1 * U1 * U1 + σ * ((p : Int) ^ (3 : Nat)) * ((Z1 : Int) ^ (6 : Nat)) := by
        have hdiff : (p : Int) * ((p : Int) * (V2 * V2) - (U1 * U1 * U1 +
            σ * ((p : Int) ^ (3 : Nat)) * ((Z1 : Int) ^ (6 : Nat)))) = 0 := by
          have hs1 := hstep1; grind
        rcases Int.mul_eq_zero.mp hdiff with hb | h0
        · exact absurd hb hpi_nz
        · omega
      have hU1_p : (p : Int) ∣ U1 := int_prime_dvd_cube hp
        ⟨V2 * V2 - σ * ((p : Int) * (p : Int)) * ((Z1 : Int) ^ (6 : Nat)), by
          simp [Int.pow_succ] at hstep2; grind⟩
      rcases hU1_p with ⟨U2, hU2_eq⟩
      rw [hU2_eq] at hU1 hstep2
      have hstep3 : V2 * V2 = ((p : Int) * (p : Int)) * (U2 * U2 * U2 + σ * ((Z1 : Int) ^ (6 : Nat))) := by
        have hdiff : (p : Int) * (V2 * V2 - ((p : Int) * (p : Int)) * (U2 * U2 * U2 + σ * ((Z1 : Int) ^ (6 : Nat)))) = 0 := by
          simp [Int.pow_succ] at hstep2; grind
        rcases Int.mul_eq_zero.mp hdiff with hb | h0
        · exact absurd hb hpi_nz
        · omega
      have hV2_p : (p : Int) ∣ V2 := int_prime_dvd_sq hp
        ⟨(p : Int) * (U2 * U2 * U2 + σ * ((Z1 : Int) ^ (6 : Nat))), by rw [hstep3]; grind⟩
      rcases hV2_p with ⟨V3, rfl⟩
      have hdesc : V3 * V3 = U2 * U2 * U2 + σ * ((Z1 : Int) ^ (6 : Nat)) := by
        have hdiff : ((p : Int) * (p : Int)) * (V3 * V3 - (U2 * U2 * U2 + σ * ((Z1 : Int) ^ (6 : Nat)))) = 0 := by
          grind
        rcases Int.mul_eq_zero.mp hdiff with hb | h0
        · exact absurd hb hpi2_nz
        · omega
      have hlt_Z : Z1 < Z := by
        rw [hZ1_eq]
        have : 1 * Z1 < p * Z1 := Nat.mul_lt_mul_of_pos_right (by omega) hZ1_pos
        omega
      rcases ih Z1 hlt_Z hσ hZ1_pos hdesc with ⟨rfl, hc1⟩ | ⟨rfl, hc2⟩
      · left; refine ⟨rfl, ?_⟩
        rcases hc1 with h1 | h2 | h3
        · left; rw [hU1, h1, nat_cast_mul]; simp [Int.pow_succ]; grind
        · right; left; rw [hU1, h2]; simp
        · right; right; rw [hU1, h3, nat_cast_mul]; simp [Int.pow_succ]; grind
      · right; refine ⟨rfl, ?_⟩
        rw [hU1, hc2, nat_cast_mul]; simp [Int.pow_succ]; grind

/-! ### Section 3: Universal Rational-Slope Chord Classification (Theorem 1.5) -/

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

private theorem int_sq_eq_mul_sq_dvd {y b K : Int} (hb : b ≠ 0) (h : y * y = K * (b * b)) :
    ∃ lam : Int, y = lam * b ∧ K = lam * lam := by
  have hb2_pos : 0 < b * b := by have := int_nz_sq_ge_one hb; omega
  by_cases hK0 : K = 0
  · rw [hK0, Int.zero_mul] at h
    have hy0 := int_sq_eq_zero h
    exact ⟨0, by rw [hy0]; simp, hK0⟩
  · have hK_pos : 1 ≤ K := by
      by_contra hle
      have := Int.mul_neg_of_neg_of_pos (by omega : K < 0) hb2_pos
      have := int_sq_nonneg y; omega
    let yn := y.natAbs
    let bn := b.natAbs
    let kn := K.toNat
    have hbn1 : 1 ≤ bn := by
      by_contra h0; have : bn = 0 := by omega
      exact hb (Int.natAbs_eq_zero.mp this)
    have hnat_eq : yn * yn = kn * (bn * bn) := by
      have hint : ((yn * yn : Nat) : Int) = ((kn * (bn * bn) : Nat) : Int) := by
        rw [nat_cast_mul, nat_cast_mul, nat_cast_mul, int_natAbs_sq y, int_natAbs_sq b]
        have hk_cast : (kn : Int) = K := by dsimp [kn]; omega
        rw [hk_cast]; exact h
      omega
    let g := Nat.gcd yn bn
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right yn hbn1
    obtain ⟨y', hy'⟩ := Nat.gcd_dvd_left yn bn
    obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right yn bn
    have hcop' : Nat.Coprime y' b' := by
      unfold Nat.Coprime
      have hg_eq : Nat.gcd (g * y') (g * b') = g * 1 := by
        rw [← hy', ← hb', Nat.mul_one]
      rw [Nat.gcd_mul_left] at hg_eq
      exact Nat.eq_of_mul_eq_mul_left hg_pos hg_eq
    have heq' : y' * y' = kn * (b' * b') := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg_pos hg_pos)
      have h1 : (g * g) * (y' * y') = (g * y') * (g * y') := by grind
      have h2 : (g * g) * (kn * (b' * b')) = kn * ((g * b') * (g * b')) := by grind
      rw [h1, h2, ← hy', ← hb', hnat_eq]
    have hb'_dvd_y2 : b' ∣ y' * y' := ⟨kn * b', by rw [heq']; grind⟩
    have hb'_dvd_y : b' ∣ y' := nat_coprime_dvd_of_dvd_mul (Nat.Coprime.symm hcop') hb'_dvd_y2
    have hb'_dvd_1 : b' ∣ 1 := by
      have hg1 : b' ∣ Nat.gcd y' b' := Nat.dvd_gcd hb'_dvd_y (Nat.dvd_refl b')
      rwa [hcop'] at hg1
    have hb'_1 : b' = 1 := Nat.eq_one_of_dvd_one hb'_dvd_1
    rw [hb'_1, Nat.mul_one] at hb'
    have hbn_dvd_yn : bn ∣ yn := ⟨y', by rw [hb']; exact hy'⟩
    have hb_dvd_y : b ∣ y := by
      rcases hbn_dvd_yn with ⟨q, hq⟩
      by_cases hy_nn : 0 ≤ y <;> by_cases hb_nn : 0 ≤ b
      · refine ⟨(q : Int), ?_⟩
        have h1 := Int.ofNat_natAbs_of_nonneg hy_nn
        have h2 := Int.ofNat_natAbs_of_nonneg hb_nn
        dsimp [yn, bn] at hq
        rw [← h1, hq, nat_cast_mul, h2]
      · refine ⟨-(q : Int), ?_⟩
        have h1 := Int.ofNat_natAbs_of_nonneg hy_nn
        have h2 := Int.ofNat_natAbs_of_nonpos (by omega : b ≤ 0)
        have h3 : (yn : Int) = (bn : Int) * (q : Int) := by rw [hq, nat_cast_mul]
        dsimp [yn, bn] at h3
        rw [h1, h2] at h3; grind
      · refine ⟨-(q : Int), ?_⟩
        have h1 := Int.ofNat_natAbs_of_nonpos (by omega : y ≤ 0)
        have h2 := Int.ofNat_natAbs_of_nonneg hb_nn
        have h3 : (yn : Int) = (bn : Int) * (q : Int) := by rw [hq, nat_cast_mul]
        dsimp [yn, bn] at h3
        rw [h1, h2] at h3; grind
      · refine ⟨(q : Int), ?_⟩
        have h1 := Int.ofNat_natAbs_of_nonpos (by omega : y ≤ 0)
        have h2 := Int.ofNat_natAbs_of_nonpos (by omega : b ≤ 0)
        have h3 : (yn : Int) = (bn : Int) * (q : Int) := by rw [hq, nat_cast_mul]
        dsimp [yn, bn] at h3
        rw [h1, h2] at h3; grind
    rcases hb_dvd_y with ⟨lam, hylam⟩
    have hylam' : y = lam * b := by rw [hylam, Int.mul_comm]
    refine ⟨lam, hylam', ?_⟩
    rw [hylam'] at h
    have hdiff : (b * b) * (K - lam * lam) = 0 := by grind
    rcases Int.mul_eq_zero.mp hdiff with hbad | hKlam
    · omega
    · omega

private theorem chord_hom_syzygy (t c σ a b y0 y1 : Int) :
    let U := y1 * y1 - (2 * a + t * b) * (b * b)
    let V := y1 * U + (b * y0 - a * y1) * (b * b)
    V * V - U * U * U - σ * (b * b * b * b * b * b) =
      (b * b * b * b * b * b) *
        ((y0 * y0 - c * y1 * y1) - (a * a * a - 3 * c * a * b * b - c * t * b * b * b + σ)) +
      (b * b * b) * (y1 * y1 - 3 * a * b * b - t * b * b * b) *
        ((2 * y0 * y1 + t * y1 * y1) - (3 * a * a * b + 3 * t * a * b * b + (t * t - c) * b * b * b)) := by
  dsimp; grind

private theorem chord_V_factor (lam b x0 y0 a : Int) :
    (lam * b) * (x0 * (b * b)) + (b * y0 - a * (lam * b)) * (b * b) =
    (y0 + lam * (x0 - a)) * (b * b * b) := by grind

private theorem chord_b6_assoc (b : Int) :
    b * b * (b * b) * (b * b) = b * b * b * b * b * b := by grind

private theorem chord_y3_hom_diff (y3 b x0 σ : Int)
    (h : (y3 * (b * b * b)) * (y3 * (b * b * b)) =
         (x0 * (b * b)) * (x0 * (b * b)) * (x0 * (b * b)) + σ * (b * b * b * b * b * b)) :
    (b * b * b * b * b * b) * (y3 * y3 - (x0 * x0 * x0 + σ)) = 0 := by grind

private theorem chord_quartic_im_syzygy (t c a b x0 y3 lam : Int) :
    4 * ((2 * (y3 - lam * (x0 - a)) * (lam * b) + t * (lam * b) * (lam * b)) -
          (3 * a * a * b + 3 * t * a * b * b + (t * t - c) * b * b * b)) =
    b * ((4 * c - t * t) * (b * b) +
      (lam * lam * lam * lam - 6 * x0 * (lam * lam) + 8 * y3 * lam - 3 * (x0 * x0))) +
    b * (4 * (lam * lam) - 3 * (2 * a + t * b + lam * lam - x0)) *
      ((2 * a + t * b) - (lam * lam - x0)) := by grind

/-- Universal chord extraction on `Y² = X³ + ofInt σ` in `QInt t c` (`b := X.im ≠ 0`):
    produces `(x0, y3, lam)` satisfying the factored degree-4 equation
    `(4*c - t²) * b² + lam⁴ - 6*x0*lam² + 8*y3*lam - 3*x0² = 0`. -/
theorem universal_chord_extract {t c σ : Int} {X Y : QInt t c}
    (hσ : IsSign σ) (hb : X.im ≠ 0)
    (heq : Y * Y = X * X * X + ofInt σ) :
    ∃ (x0 y3 lam : Int),
      (((σ = 1 ∧ x0 = -1 ∧ y3 = 0) ∨
        (σ = 1 ∧ x0 = 0 ∧ (y3 = 1 ∨ y3 = -1)) ∨
        (σ = 1 ∧ x0 = 2 ∧ (y3 = 3 ∨ y3 = -3)) ∨
        (σ = -1 ∧ x0 = 1 ∧ y3 = 0)) ∧
       Y.im = lam * X.im ∧
       Y.re = y3 - lam * (x0 - X.re) ∧
       2 * X.re + t * X.im = lam * lam - x0 ∧
       (4 * c - t * t) * (X.im * X.im) +
         (lam * lam * lam * lam - 6 * x0 * (lam * lam) + 8 * y3 * lam - 3 * (x0 * x0)) = 0) := by
  let a := X.re
  let b := X.im
  let y0 := Y.re
  let y1 := Y.im
  have hre : y0 * y0 - c * y1 * y1 = a * a * a - 3 * c * a * b * b - c * t * b * b * b + σ := by
    have := congrArg QInt.re heq; simp at this; dsimp [a, b, y0, y1]; grind
  have him : 2 * y0 * y1 + t * y1 * y1 =
      3 * a * a * b + 3 * t * a * b * b + (t * t - c) * b * b * b := by
    have := congrArg QInt.im heq; simp at this; dsimp [a, b, y0, y1]; grind
  let U := y1 * y1 - (2 * a + t * b) * (b * b)
  let V := y1 * U + (b * y0 - a * y1) * (b * b)
  have hhom : V * V = U * U * U + σ * (b * b * b * b * b * b) := by
    have hid := chord_hom_syzygy t c σ a b y0 y1
    dsimp [U, V] at hid ⊢
    rw [hre, him] at hid; omega
  let Z : Nat := b.natAbs
  have hZ1 : 1 ≤ Z := by
    by_contra h0; have : Z = 0 := by omega
    exact hb (Int.natAbs_eq_zero.mp this)
  have hZ2 : ((Z : Int) ^ (2 : Nat)) = b * b := by
    simp [Int.pow_succ]; exact int_natAbs_sq b
  have hZ6 : ((Z : Int) ^ (6 : Nat)) = b * b * b * b * b * b := by
    have hpow6 : ∀ z : Int, z ^ (6 : Nat) = (z * z) * (z * z) * (z * z) := fun z => by
      simp [Int.pow_succ]; grind
    rw [hpow6 (Z : Int), int_natAbs_sq b]; exact chord_b6_assoc b
  rw [← hZ6] at hhom
  have hx0_ex : ∃ x0 : Int,
      ((σ = 1 ∧ (x0 = -1 ∨ x0 = 0 ∨ x0 = 2)) ∨ (σ = -1 ∧ x0 = 1)) ∧
      U = x0 * (b * b) := by
    rcases homogeneous_euler_E_sigma hσ hZ1 hhom with ⟨hσ1, hu1 | hu2 | hu3⟩ | ⟨hσm1, hum1⟩
    · exact ⟨-1, .inl ⟨hσ1, .inl rfl⟩, by rw [hu1, hZ2]; omega⟩
    · exact ⟨0, .inl ⟨hσ1, .inr (.inl rfl)⟩, by rw [hu2]; simp⟩
    · exact ⟨2, .inl ⟨hσ1, .inr (.inr rfl)⟩, by rw [hu3, hZ2]⟩
    · exact ⟨1, .inr ⟨hσm1, rfl⟩, by rw [hum1, hZ2]; omega⟩
  rcases hx0_ex with ⟨x0, hx0_cases, hU_x0⟩
  have hy1_sq : y1 * y1 = (2 * a + t * b + x0) * (b * b) := by
    have hU_def : U = y1 * y1 - (2 * a + t * b) * (b * b) := rfl
    rw [hU_x0] at hU_def
    have hlin : ∀ (u w x bb : Int), x * bb = u - w * bb → u = (w + x) * bb := fun _ _ _ _ h => by
      rw [Int.add_mul]; omega
    exact hlin (y1 * y1) (2 * a + t * b) x0 (b * b) hU_def
  obtain ⟨lam, hy1_lam, h2a_lam⟩ := int_sq_eq_mul_sq_dvd hb hy1_sq
  let y3 := y0 + lam * (x0 - a)
  have hy0_eq : y0 = y3 - lam * (x0 - a) := by dsimp [y3]; omega
  have hV_y3 : V = y3 * (b * b * b) := by
    calc
      V = y1 * U + (b * y0 - a * y1) * (b * b) := rfl
      _ = (lam * b) * (x0 * (b * b)) + (b * y0 - a * (lam * b)) * (b * b) := by rw [hU_x0, hy1_lam]
      _ = (y0 + lam * (x0 - a)) * (b * b * b) := chord_V_factor lam b x0 y0 a
      _ = y3 * (b * b * b) := rfl
  have hb6_nz : b * b * b * b * b * b ≠ 0 := by
    have hb2_pos : (0 : Int) < b * b := by
      have h1 : 1 ≤ X.im * X.im := int_nz_sq_ge_one hb
      dsimp [b]; omega
    have hb4 := Int.mul_pos hb2_pos hb2_pos
    have hb6 := Int.mul_pos hb4 hb2_pos
    rw [chord_b6_assoc b] at hb6
    omega
  have hy3_sq : y3 * y3 = x0 * x0 * x0 + σ := by
    have hhom' : (y3 * (b * b * b)) * (y3 * (b * b * b)) =
        (x0 * (b * b)) * (x0 * (b * b)) * (x0 * (b * b)) + σ * (b * b * b * b * b * b) := by
      rw [← hV_y3, ← hU_x0, ← hZ6]; exact hhom
    have hdiff := chord_y3_hom_diff y3 b x0 σ hhom'
    rcases Int.mul_eq_zero.mp hdiff with hbad | h0
    · exact absurd hbad hb6_nz
    · omega
  have htriple : (σ = 1 ∧ x0 = -1 ∧ y3 = 0) ∨
      (σ = 1 ∧ x0 = 0 ∧ (y3 = 1 ∨ y3 = -1)) ∨
      (σ = 1 ∧ x0 = 2 ∧ (y3 = 3 ∨ y3 = -3)) ∨
      (σ = -1 ∧ x0 = 1 ∧ y3 = 0) := by
    rcases hx0_cases with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩
    · left; refine ⟨rfl, rfl, int_sq_eq_zero (by omega)⟩
    · right; left; refine ⟨rfl, rfl, ?_⟩
      have h1 : y3 * y3 = 1 := by omega
      have hfac : (y3 - 1) * (y3 + 1) = y3 * y3 - 1 := by
        have : ∀ z : Int, (z - 1) * (z + 1) = z * z - 1 := fun _ => by grind
        exact this y3
      rcases Int.mul_eq_zero.mp (by omega : (y3 - 1) * (y3 + 1) = 0) with hp1 | hm1
      · exact .inl (by omega)
      · exact .inr (by omega)
    · right; right; left; refine ⟨rfl, rfl, ?_⟩
      have h9 : y3 * y3 = 9 := by omega
      have hfac : (y3 - 3) * (y3 + 3) = y3 * y3 - 9 := by
        have : ∀ z : Int, (z - 3) * (z + 3) = z * z - 9 := fun _ => by grind
        exact this y3
      rcases Int.mul_eq_zero.mp (by omega : (y3 - 3) * (y3 + 3) = 0) with h3 | hm3
      · exact .inl (by omega)
      · exact .inr (by omega)
    · right; right; right; exact ⟨rfl, rfl, int_sq_eq_zero (by omega)⟩
  have h2a_eq : 2 * a + t * b = lam * lam - x0 := by omega
  have hquartic_b : b * ((4 * c - t * t) * (b * b) +
      (lam * lam * lam * lam - 6 * x0 * (lam * lam) + 8 * y3 * lam - 3 * (x0 * x0))) = 0 := by
    have h4im : 4 * ((2 * y0 * y1 + t * y1 * y1) -
        (3 * a * a * b + 3 * t * a * b * b + (t * t - c) * b * b * b)) = 0 := by
      rw [him]; simp
    have hid4 := chord_quartic_im_syzygy t c a b x0 y3 lam
    rw [← hy1_lam, ← hy0_eq] at hid4
    rw [h2a_eq] at hid4
    omega
  have hquartic : (4 * c - t * t) * (b * b) +
      (lam * lam * lam * lam - 6 * x0 * (lam * lam) + 8 * y3 * lam - 3 * (x0 * x0)) = 0 := by
    rcases Int.mul_eq_zero.mp hquartic_b with hbad | h0
    · exact absurd hbad hb
    · exact h0
  exact ⟨x0, y3, lam, htriple, hy1_lam, hy0_eq, h2a_eq, hquartic⟩

private theorem quartic_bounds_helper {x0 y3 lam : Int}
    (htr : (x0 = -1 ∧ y3 = 0) ∨ (x0 = 0 ∧ (y3 = 1 ∨ y3 = -1)) ∨
           (x0 = 2 ∧ (y3 = 3 ∨ y3 = -3)) ∨ (x0 = 1 ∧ y3 = 0))
    (hle : lam * lam * lam * lam - 6 * x0 * (lam * lam) + 8 * y3 * lam - 3 * (x0 * x0) ≤ -7) :
    -4 ≤ lam ∧ lam ≤ 4 := by
  rcases htr with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · exfalso
    have h2 := int_sq_nonneg lam
    have h4 : 0 ≤ lam * lam * lam * lam := by
      have : lam * lam * lam * lam = (lam * lam) * (lam * lam) := by grind
      rw [this]; exact int_sq_nonneg (lam * lam)
    omega
  · constructor
    · by_contra hlt
      let u := -lam - 3
      have hu0 : 0 ≤ u := by dsimp [u]; omega
      have hlam_u : lam = -(u + 3) := by dsimp [u]; omega
      rw [hlam_u] at hle
      have hexp : (-(u + 3)) * (-(u + 3)) * (-(u + 3)) * (-(u + 3)) - 6 * 0 * ((-(u + 3)) * (-(u + 3))) +
          8 * 1 * (-(u + 3)) - 3 * 0 =
          u * u * u * u + 12 * (u * u * u) + 54 * (u * u) + 100 * u + 57 := by grind
      have hu2 := int_sq_nonneg u
      have hu3 := Int.mul_nonneg hu2 hu0
      have hu4 := Int.mul_nonneg hu3 hu0
      omega
    · by_contra hgt
      let u := lam - 3
      have hu0 : 0 ≤ u := by dsimp [u]; omega
      have hlam_u : lam = u + 3 := by dsimp [u]; omega
      rw [hlam_u] at hle
      have hexp : (u + 3) * (u + 3) * (u + 3) * (u + 3) - 6 * 0 * ((u + 3) * (u + 3)) +
          8 * 1 * (u + 3) - 3 * 0 =
          u * u * u * u + 12 * (u * u * u) + 54 * (u * u) + 116 * u + 105 := by grind
      have hu2 := int_sq_nonneg u
      have hu3 := Int.mul_nonneg hu2 hu0
      have hu4 := Int.mul_nonneg hu3 hu0
      omega
  · constructor
    · by_contra hlt
      let u := -lam - 3
      have hu0 : 0 ≤ u := by dsimp [u]; omega
      have hlam_u : lam = -(u + 3) := by dsimp [u]; omega
      rw [hlam_u] at hle
      have hexp : (-(u + 3)) * (-(u + 3)) * (-(u + 3)) * (-(u + 3)) - 6 * 0 * ((-(u + 3)) * (-(u + 3))) +
          8 * (-1) * (-(u + 3)) - 3 * 0 =
          u * u * u * u + 12 * (u * u * u) + 54 * (u * u) + 116 * u + 105 := by grind
      have hu2 := int_sq_nonneg u
      have hu3 := Int.mul_nonneg hu2 hu0
      have hu4 := Int.mul_nonneg hu3 hu0
      omega
    · by_contra hgt
      let u := lam - 3
      have hu0 : 0 ≤ u := by dsimp [u]; omega
      have hlam_u : lam = u + 3 := by dsimp [u]; omega
      rw [hlam_u] at hle
      have hexp : (u + 3) * (u + 3) * (u + 3) * (u + 3) - 6 * 0 * ((u + 3) * (u + 3)) +
          8 * (-1) * (u + 3) - 3 * 0 =
          u * u * u * u + 12 * (u * u * u) + 54 * (u * u) + 100 * u + 57 := by grind
      have hu2 := int_sq_nonneg u
      have hu3 := Int.mul_nonneg hu2 hu0
      have hu4 := Int.mul_nonneg hu3 hu0
      omega
  · constructor
    · by_contra hlt
      let u := -lam - 5
      have hu0 : 0 ≤ u := by dsimp [u]; omega
      have hlam_u : lam = -(u + 5) := by dsimp [u]; omega
      rw [hlam_u] at hle
      have hexp : (-(u + 5)) * (-(u + 5)) * (-(u + 5)) * (-(u + 5)) - 6 * 2 * ((-(u + 5)) * (-(u + 5))) +
          8 * 3 * (-(u + 5)) - 3 * (2 * 2) =
          u * u * u * u + 20 * (u * u * u) + 138 * (u * u) + 356 * u + 193 := by grind
      have hu2 := int_sq_nonneg u
      have hu3 := Int.mul_nonneg hu2 hu0
      have hu4 := Int.mul_nonneg hu3 hu0
      omega
    · by_contra hgt
      let u := lam - 5
      have hu0 : 0 ≤ u := by dsimp [u]; omega
      have hlam_u : lam = u + 5 := by dsimp [u]; omega
      rw [hlam_u] at hle
      have hexp : (u + 5) * (u + 5) * (u + 5) * (u + 5) - 6 * 2 * ((u + 5) * (u + 5)) +
          8 * 3 * (u + 5) - 3 * (2 * 2) =
          u * u * u * u + 20 * (u * u * u) + 138 * (u * u) + 404 * u + 433 := by grind
      have hu2 := int_sq_nonneg u
      have hu3 := Int.mul_nonneg hu2 hu0
      have hu4 := Int.mul_nonneg hu3 hu0
      omega
  · constructor
    · by_contra hlt
      let u := -lam - 5
      have hu0 : 0 ≤ u := by dsimp [u]; omega
      have hlam_u : lam = -(u + 5) := by dsimp [u]; omega
      rw [hlam_u] at hle
      have hexp : (-(u + 5)) * (-(u + 5)) * (-(u + 5)) * (-(u + 5)) - 6 * 2 * ((-(u + 5)) * (-(u + 5))) +
          8 * (-3) * (-(u + 5)) - 3 * (2 * 2) =
          u * u * u * u + 20 * (u * u * u) + 138 * (u * u) + 404 * u + 433 := by grind
      have hu2 := int_sq_nonneg u
      have hu3 := Int.mul_nonneg hu2 hu0
      have hu4 := Int.mul_nonneg hu3 hu0
      omega
    · by_contra hgt
      let u := lam - 5
      have hu0 : 0 ≤ u := by dsimp [u]; omega
      have hlam_u : lam = u + 5 := by dsimp [u]; omega
      rw [hlam_u] at hle
      have hexp : (u + 5) * (u + 5) * (u + 5) * (u + 5) - 6 * 2 * ((u + 5) * (u + 5)) +
          8 * (-3) * (u + 5) - 3 * (2 * 2) =
          u * u * u * u + 20 * (u * u * u) + 138 * (u * u) + 356 * u + 193 := by grind
      have hu2 := int_sq_nonneg u
      have hu3 := Int.mul_nonneg hu2 hu0
      have hu4 := Int.mul_nonneg hu3 hu0
      omega
  · constructor
    · by_contra hlt
      let u := -lam - 3
      have hu0 : 0 ≤ u := by dsimp [u]; omega
      have hlam_u : lam = -(u + 3) := by dsimp [u]; omega
      rw [hlam_u] at hle
      have hexp : (-(u + 3)) * (-(u + 3)) * (-(u + 3)) * (-(u + 3)) - 6 * 1 * ((-(u + 3)) * (-(u + 3))) +
          8 * 0 * (-(u + 3)) - 3 * (1 * 1) =
          u * u * u * u + 12 * (u * u * u) + 48 * (u * u) + 72 * u + 24 := by grind
      have hu2 := int_sq_nonneg u
      have hu3 := Int.mul_nonneg hu2 hu0
      have hu4 := Int.mul_nonneg hu3 hu0
      omega
    · by_contra hgt
      let u := lam - 3
      have hu0 : 0 ≤ u := by dsimp [u]; omega
      have hlam_u : lam = u + 3 := by dsimp [u]; omega
      rw [hlam_u] at hle
      have hexp : (u + 3) * (u + 3) * (u + 3) * (u + 3) - 6 * 1 * ((u + 3) * (u + 3)) +
          8 * 0 * (u + 3) - 3 * (1 * 1) =
          u * u * u * u + 12 * (u * u * u) + 48 * (u * u) + 72 * u + 24 := by grind
      have hu2 := int_sq_nonneg u
      have hu3 := Int.mul_nonneg hu2 hu0
      have hu4 := Int.mul_nonneg hu3 hu0
      omega

private theorem signed_23_to_weierstrass {t c ε δ : Int} {α β : QInt t c}
    (hε : IsSign ε) (hδ : IsSign δ)
    (heq : ofInt ε * (α ^ (2 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1) :
    let X := ofInt (-ε * δ) * β
    α * α = X * X * X + ofInt ε ∧ β = ofInt (-ε * δ) * X ∧
    (β.im ≠ 0 → X.im ≠ 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_two, pow_three] at heq
    rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;>
      (apply QInt.ext
       · have := congrArg QInt.re heq; simp at this ⊢; grind
       · have := congrArg QInt.im heq; simp at this ⊢; grind)
  · rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;>
      (apply QInt.ext <;> simp <;> omega)
  · intro hβim
    rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> (simp; omega)

private theorem int_sq_eq_one_cases {b : Int} (h : b * b = 1) : b = 1 ∨ b = -1 := by
  have hfac : (b - 1) * (b + 1) = 0 := by grind
  rcases Int.mul_eq_zero.mp hfac with h1 | hm1
  · exact .inl (by omega)
  · exact .inr (by omega)

private theorem int_sq_eq_four_cases {b : Int} (h : b * b = 4) : b = 2 ∨ b = -2 := by
  have hfac : (b - 2) * (b + 2) = 0 := by grind
  rcases Int.mul_eq_zero.mp hfac with h2 | hm2
  · exact .inl (by omega)
  · exact .inr (by omega)

/-- **Theorem 1.5 (Unconditional)**: Complete classification of non-real-cube `(2, 3)` solutions (`β.im ≠ 0`). -/
theorem thm5_nonreal_cube_2_3_all_three :
    (∀ {ε δ : Int} {α β : ZSqrtNeg2}, IsSign ε → IsSign δ → α ≠ 0 → β.im ≠ 0 →
      (ofInt ε * (α ^ (2 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔ IsNonReal23Sqrt2 ε δ α β)) ∧
    (∀ {ε δ : Int} {α β : ZOmega7}, IsSign ε → IsSign δ → α ≠ 0 → β.im ≠ 0 →
      (ofInt ε * (α ^ (2 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔ IsNonReal23Omega7 ε δ α β)) ∧
    (∀ {ε δ : Int} {α β : ZOmega11}, IsSign ε → IsSign δ → α ≠ 0 → β.im ≠ 0 →
      (ofInt ε * (α ^ (2 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔ IsNonReal23Omega11 ε δ α β)) := by
  have lam_9_cases : ∀ {lam : Int}, -4 ≤ lam → lam ≤ 4 →
      lam = -4 ∨ lam = -3 ∨ lam = -2 ∨ lam = -1 ∨ lam = 0 ∨
      lam = 1 ∨ lam = 2 ∨ lam = 3 ∨ lam = 4 := by omega
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: ZSqrtNeg2 (4c - t² = 8)
    intro ε δ α β hε hδ _hα hβim
    constructor
    · intro heq
      have ⟨hw, hβX, hXim⟩ := signed_23_to_weierstrass hε hδ heq
      let X : ZSqrtNeg2 := ofInt (-ε * δ) * β
      have hb_nz : X.im ≠ 0 := hXim hβim
      have hb2_ge1 : 1 ≤ X.im * X.im := int_nz_sq_ge_one hb_nz
      obtain ⟨x0, y3, lam, htr, hy1, hy0, h2a, hq⟩ := universal_chord_extract hε hb_nz hw
      change 8 * (X.im * X.im) +
          (lam * lam * lam * lam - 6 * x0 * (lam * lam) + 8 * y3 * lam - 3 * (x0 * x0)) = 0 at hq
      have htr' : (x0 = -1 ∧ y3 = 0) ∨ (x0 = 0 ∧ (y3 = 1 ∨ y3 = -1)) ∨
          (x0 = 2 ∧ (y3 = 3 ∨ y3 = -3)) ∨ (x0 = 1 ∧ y3 = 0) := by
        rcases htr with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
      have hle_q : lam * lam * lam * lam - 6 * x0 * (lam * lam) + 8 * y3 * lam - 3 * (x0 * x0) ≤ -7 := by
        dsimp [X] at hb2_ge1 hq; omega
      have ⟨hlo, hhi⟩ := quartic_bounds_helper htr' hle_q
      rcases htr with ⟨hε1, rfl, rfl⟩ | ⟨hε1, rfl, rfl | rfl⟩ | ⟨hε1, rfl, rfl | rfl⟩ | ⟨hεm1, rfl, rfl⟩ <;>
        rcases lam_9_cases hlo hhi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        try (dsimp [X] at hb2_ge1 hq; omega)
      · -- ε = -1, x0 = 1, y3 = 0, lam = -1 ⇒ X.im² = 1
        have hb_pm1 : X.im = 1 ∨ X.im = -1 := int_sq_eq_one_cases (by dsimp [X] at hq ⊢; omega)
        have ha0 : X.re = 0 := by dsimp [X] at h2a ⊢; omega
        refine ⟨hεm1, ?_⟩
        rcases hb_pm1 with hb1 | hbm1
        · left
          have hX_eq : ofInt (-ε * δ) * β = ⟨0, 1⟩ := QInt.ext ha0 hb1
          refine ⟨?_, .inl (QInt.ext (by dsimp [X] at hy0 ha0 ⊢; omega) (by dsimp [X] at hy1 hb1 ⊢; omega))⟩
          rw [hβX, hX_eq, hεm1]; rcases hδ with rfl | rfl <;> decide
        · right
          have hX_eq : ofInt (-ε * δ) * β = ⟨0, -1⟩ := QInt.ext ha0 hbm1
          refine ⟨?_, .inl (QInt.ext (by dsimp [X] at hy0 ha0 ⊢; omega) (by dsimp [X] at hy1 hbm1 ⊢; omega))⟩
          rw [hβX, hX_eq, hεm1]; rcases hδ with rfl | rfl <;> decide
      · -- ε = -1, x0 = 1, y3 = 0, lam = 1 ⇒ X.im² = 1
        have hb_pm1 : X.im = 1 ∨ X.im = -1 := int_sq_eq_one_cases (by dsimp [X] at hq ⊢; omega)
        have ha0 : X.re = 0 := by dsimp [X] at h2a ⊢; omega
        refine ⟨hεm1, ?_⟩
        rcases hb_pm1 with hb1 | hbm1
        · left
          have hX_eq : ofInt (-ε * δ) * β = ⟨0, 1⟩ := QInt.ext ha0 hb1
          refine ⟨?_, .inr (QInt.ext (by dsimp [X] at hy0 ha0 ⊢; omega) (by dsimp [X] at hy1 hb1 ⊢; omega))⟩
          rw [hβX, hX_eq, hεm1]; rcases hδ with rfl | rfl <;> decide
        · right
          have hX_eq : ofInt (-ε * δ) * β = ⟨0, -1⟩ := QInt.ext ha0 hbm1
          refine ⟨?_, .inr (QInt.ext (by dsimp [X] at hy0 ha0 ⊢; omega) (by dsimp [X] at hy1 hbm1 ⊢; omega))⟩
          rw [hβX, hX_eq, hεm1]; rcases hδ with rfl | rfl <;> decide
    · intro hsol
      rcases hsol with ⟨rfl, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩⟩ <;>
        rcases hδ with rfl | rfl <;> decide
  · -- Part 2: ZOmega7 (4c - t² = 7)
    intro ε δ α β hε hδ _hα hβim
    constructor
    · intro heq
      have ⟨hw, hβX, hXim⟩ := signed_23_to_weierstrass hε hδ heq
      let X : ZOmega7 := ofInt (-ε * δ) * β
      have hb_nz : X.im ≠ 0 := hXim hβim
      have hb2_ge1 : 1 ≤ X.im * X.im := int_nz_sq_ge_one hb_nz
      obtain ⟨x0, y3, lam, htr, hy1, hy0, h2a, hq⟩ := universal_chord_extract hε hb_nz hw
      change 7 * (X.im * X.im) +
          (lam * lam * lam * lam - 6 * x0 * (lam * lam) + 8 * y3 * lam - 3 * (x0 * x0)) = 0 at hq
      have htr' : (x0 = -1 ∧ y3 = 0) ∨ (x0 = 0 ∧ (y3 = 1 ∨ y3 = -1)) ∨
          (x0 = 2 ∧ (y3 = 3 ∨ y3 = -3)) ∨ (x0 = 1 ∧ y3 = 0) := by
        rcases htr with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
      have hle_q : lam * lam * lam * lam - 6 * x0 * (lam * lam) + 8 * y3 * lam - 3 * (x0 * x0) ≤ -7 := by
        dsimp [X] at hb2_ge1 hq; omega
      have ⟨hlo, hhi⟩ := quartic_bounds_helper htr' hle_q
      rcases htr with ⟨hε1, rfl, rfl⟩ | ⟨hε1, rfl, rfl | rfl⟩ | ⟨hε1, rfl, rfl | rfl⟩ | ⟨hεm1, rfl, rfl⟩ <;>
        rcases lam_9_cases hlo hhi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        try (dsimp [X] at hb2_ge1 hq; omega)
      · -- ε = 1, x0 = 0, y3 = 1, lam = -1 ⇒ X.im² = 1, 2*X.re + X.im = 1
        have hb_pm1 : X.im = 1 ∨ X.im = -1 := int_sq_eq_one_cases (by dsimp [X] at hq ⊢; omega)
        refine ⟨hε1, ?_⟩
        rcases hb_pm1 with hb1 | hbm1
        · left
          have ha0 : X.re = 0 := by dsimp [X] at h2a hb1 ⊢; omega
          have hX_eq : ofInt (-ε * δ) * β = ⟨0, 1⟩ := QInt.ext ha0 hb1
          refine ⟨?_, .inl (QInt.ext (by dsimp [X] at hy0 ha0 ⊢; omega) (by dsimp [X] at hy1 hb1 ⊢; omega))⟩
          rw [hβX, hX_eq, hε1]; rcases hδ with rfl | rfl <;> decide
        · right
          have ha1 : X.re = 1 := by dsimp [X] at h2a hbm1 ⊢; omega
          have hX_eq : ofInt (-ε * δ) * β = ⟨1, -1⟩ := QInt.ext ha1 hbm1
          refine ⟨?_, .inl (QInt.ext (by dsimp [X] at hy0 ha1 ⊢; omega) (by dsimp [X] at hy1 hbm1 ⊢; omega))⟩
          rw [hβX, hX_eq, hε1]; rcases hδ with rfl | rfl <;> decide
      · -- ε = 1, x0 = 0, y3 = -1, lam = 1 ⇒ X.im² = 1, 2*X.re + X.im = 1
        have hb_pm1 : X.im = 1 ∨ X.im = -1 := int_sq_eq_one_cases (by dsimp [X] at hq ⊢; omega)
        refine ⟨hε1, ?_⟩
        rcases hb_pm1 with hb1 | hbm1
        · left
          have ha0 : X.re = 0 := by dsimp [X] at h2a hb1 ⊢; omega
          have hX_eq : ofInt (-ε * δ) * β = ⟨0, 1⟩ := QInt.ext ha0 hb1
          refine ⟨?_, .inr (QInt.ext (by dsimp [X] at hy0 ha0 ⊢; omega) (by dsimp [X] at hy1 hb1 ⊢; omega))⟩
          rw [hβX, hX_eq, hε1]; rcases hδ with rfl | rfl <;> decide
        · right
          have ha1 : X.re = 1 := by dsimp [X] at h2a hbm1 ⊢; omega
          have hX_eq : ofInt (-ε * δ) * β = ⟨1, -1⟩ := QInt.ext ha1 hbm1
          refine ⟨?_, .inr (QInt.ext (by dsimp [X] at hy0 ha1 ⊢; omega) (by dsimp [X] at hy1 hbm1 ⊢; omega))⟩
          rw [hβX, hX_eq, hε1]; rcases hδ with rfl | rfl <;> decide
    · intro hsol
      rcases hsol with ⟨rfl, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩⟩ <;>
        rcases hδ with rfl | rfl <;> decide
  · -- Part 3: ZOmega11 (4c - t² = 11)
    intro ε δ α β hε hδ _hα hβim
    constructor
    · intro heq
      have ⟨hw, hβX, hXim⟩ := signed_23_to_weierstrass hε hδ heq
      let X : ZOmega11 := ofInt (-ε * δ) * β
      have hb_nz : X.im ≠ 0 := hXim hβim
      have hb2_ge1 : 1 ≤ X.im * X.im := int_nz_sq_ge_one hb_nz
      obtain ⟨x0, y3, lam, htr, hy1, hy0, h2a, hq⟩ := universal_chord_extract hε hb_nz hw
      change 11 * (X.im * X.im) +
          (lam * lam * lam * lam - 6 * x0 * (lam * lam) + 8 * y3 * lam - 3 * (x0 * x0)) = 0 at hq
      have htr' : (x0 = -1 ∧ y3 = 0) ∨ (x0 = 0 ∧ (y3 = 1 ∨ y3 = -1)) ∨
          (x0 = 2 ∧ (y3 = 3 ∨ y3 = -3)) ∨ (x0 = 1 ∧ y3 = 0) := by
        rcases htr with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
      have hle_q : lam * lam * lam * lam - 6 * x0 * (lam * lam) + 8 * y3 * lam - 3 * (x0 * x0) ≤ -7 := by
        dsimp [X] at hb2_ge1 hq; omega
      have ⟨hlo, hhi⟩ := quartic_bounds_helper htr' hle_q
      rcases htr with ⟨hε1, rfl, rfl⟩ | ⟨hε1, rfl, rfl | rfl⟩ | ⟨hε1, rfl, rfl | rfl⟩ | ⟨hεm1, rfl, rfl⟩ <;>
        rcases lam_9_cases hlo hhi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        try (dsimp [X] at hb2_ge1 hq; omega)
      · -- ε = 1, x0 = 2, y3 = 3, lam = -4 ⇒ X.im² = 4, 2*X.re + X.im = 14
        have hb_pm2 : X.im = 2 ∨ X.im = -2 := int_sq_eq_four_cases (by dsimp [X] at hq ⊢; omega)
        left; refine ⟨hε1, ?_⟩
        rcases hb_pm2 with hb2 | hbm2
        · left
          have ha6 : X.re = 6 := by dsimp [X] at h2a hb2 ⊢; omega
          have hX_eq : ofInt (-ε * δ) * β = ⟨6, 2⟩ := QInt.ext ha6 hb2
          refine ⟨?_, .inr (QInt.ext (by dsimp [X] at hy0 ha6 ⊢; omega) (by dsimp [X] at hy1 hb2 ⊢; omega))⟩
          rw [hβX, hX_eq, hε1]; rcases hδ with rfl | rfl <;> decide
        · right
          have ha8 : X.re = 8 := by dsimp [X] at h2a hbm2 ⊢; omega
          have hX_eq : ofInt (-ε * δ) * β = ⟨8, -2⟩ := QInt.ext ha8 hbm2
          refine ⟨?_, .inr (QInt.ext (by dsimp [X] at hy0 ha8 ⊢; omega) (by dsimp [X] at hy1 hbm2 ⊢; omega))⟩
          rw [hβX, hX_eq, hε1]; rcases hδ with rfl | rfl <;> decide
      · -- ε = 1, x0 = 2, y3 = -3, lam = 4 ⇒ X.im² = 4, 2*X.re + X.im = 14
        have hb_pm2 : X.im = 2 ∨ X.im = -2 := int_sq_eq_four_cases (by dsimp [X] at hq ⊢; omega)
        left; refine ⟨hε1, ?_⟩
        rcases hb_pm2 with hb2 | hbm2
        · left
          have ha6 : X.re = 6 := by dsimp [X] at h2a hb2 ⊢; omega
          have hX_eq : ofInt (-ε * δ) * β = ⟨6, 2⟩ := QInt.ext ha6 hb2
          refine ⟨?_, .inl (QInt.ext (by dsimp [X] at hy0 ha6 ⊢; omega) (by dsimp [X] at hy1 hb2 ⊢; omega))⟩
          rw [hβX, hX_eq, hε1]; rcases hδ with rfl | rfl <;> decide
        · right
          have ha8 : X.re = 8 := by dsimp [X] at h2a hbm2 ⊢; omega
          have hX_eq : ofInt (-ε * δ) * β = ⟨8, -2⟩ := QInt.ext ha8 hbm2
          refine ⟨?_, .inl (QInt.ext (by dsimp [X] at hy0 ha8 ⊢; omega) (by dsimp [X] at hy1 hbm2 ⊢; omega))⟩
          rw [hβX, hX_eq, hε1]; rcases hδ with rfl | rfl <;> decide
      · -- ε = -1, x0 = 1, y3 = 0, lam = -2 ⇒ X.im² = 1, 2*X.re + X.im = 3
        have hb_pm1 : X.im = 1 ∨ X.im = -1 := int_sq_eq_one_cases (by dsimp [X] at hq ⊢; omega)
        right; refine ⟨hεm1, ?_⟩
        rcases hb_pm1 with hb1 | hbm1
        · left
          have ha1 : X.re = 1 := by dsimp [X] at h2a hb1 ⊢; omega
          have hX_eq : ofInt (-ε * δ) * β = ⟨1, 1⟩ := QInt.ext ha1 hb1
          refine ⟨?_, .inr (QInt.ext (by dsimp [X] at hy0 ha1 ⊢; omega) (by dsimp [X] at hy1 hb1 ⊢; omega))⟩
          rw [hβX, hX_eq, hεm1]; rcases hδ with rfl | rfl <;> decide
        · right
          have ha2 : X.re = 2 := by dsimp [X] at h2a hbm1 ⊢; omega
          have hX_eq : ofInt (-ε * δ) * β = ⟨2, -1⟩ := QInt.ext ha2 hbm1
          refine ⟨?_, .inr (QInt.ext (by dsimp [X] at hy0 ha2 ⊢; omega) (by dsimp [X] at hy1 hbm1 ⊢; omega))⟩
          rw [hβX, hX_eq, hεm1]; rcases hδ with rfl | rfl <;> decide
      · -- ε = -1, x0 = 1, y3 = 0, lam = 2 ⇒ X.im² = 1, 2*X.re + X.im = 3
        have hb_pm1 : X.im = 1 ∨ X.im = -1 := int_sq_eq_one_cases (by dsimp [X] at hq ⊢; omega)
        right; refine ⟨hεm1, ?_⟩
        rcases hb_pm1 with hb1 | hbm1
        · left
          have ha1 : X.re = 1 := by dsimp [X] at h2a hb1 ⊢; omega
          have hX_eq : ofInt (-ε * δ) * β = ⟨1, 1⟩ := QInt.ext ha1 hb1
          refine ⟨?_, .inl (QInt.ext (by dsimp [X] at hy0 ha1 ⊢; omega) (by dsimp [X] at hy1 hb1 ⊢; omega))⟩
          rw [hβX, hX_eq, hεm1]; rcases hδ with rfl | rfl <;> decide
        · right
          have ha2 : X.re = 2 := by dsimp [X] at h2a hbm1 ⊢; omega
          have hX_eq : ofInt (-ε * δ) * β = ⟨2, -1⟩ := QInt.ext ha2 hbm1
          refine ⟨?_, .inl (QInt.ext (by dsimp [X] at hy0 ha2 ⊢; omega) (by dsimp [X] at hy1 hbm1 ⊢; omega))⟩
          rw [hβX, hX_eq, hεm1]; rcases hδ with rfl | rfl <;> decide
    · intro hsol
      rcases hsol with (⟨rfl, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩⟩ |
                        ⟨rfl, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩⟩) <;>
        rcases hδ with rfl | rfl <;> decide

/-! ### Section 4: Unrestricted Classical `α² - β³ = 1` over `ℤ[√-2]` & `ℤ[ω₁₁]` (Theorem 1.6) -/

private theorem rational_mordell_plus_one {u v : Int}
    (hu : u ≠ 0) (hv : v ≠ 0) (heq : v * v - u * u * u = 1) :
    (v = 3 ∨ v = -3) ∧ u = 2 := by
  have hhom : v * v = u * u * u + 1 * (((1 : Nat) : Int) ^ (6 : Nat)) := by
    simp [Int.pow_succ]; omega
  rcases homogeneous_euler_E_sigma (σ := 1) (Z := 1) (.inl rfl) (by decide) hhom with
    ⟨_, hu_m1 | hu_0 | hu_2⟩ | ⟨hbad, _⟩
  · exfalso
    have hu1 : u = -1 := by simpa [Int.pow_succ] using hu_m1
    rw [hu1] at heq; exact hv (int_sq_eq_zero (by omega))
  · exact absurd hu_0 hu
  · have hu2 : u = 2 := by simpa [Int.pow_succ] using hu_2
    rw [hu2] at heq
    have hfac : (v - 3) * (v + 3) = 0 := by grind
    rcases Int.mul_eq_zero.mp hfac with h3 | hm3
    · exact ⟨.inl (by omega), hu2⟩
    · exact ⟨.inr (by omega), hu2⟩
  · omega

private theorem coprime_of_sum_two_odd_norm {t c : Int} (hP : IsThreeRingParam t c)
    {A B : QInt t c} (hsum : A + B = ofInt 2) (hodd : (norm A) % 2 = 1) :
    IsCoprimeQ A B := by
  rw [isCoprimeQ_iff_no_common_nonunit hP]
  intro d hdA hdB
  have hd2 : DvdQ d (ofInt 2) := by rw [← hsum]; exact dvdQ_add hdA hdB
  rcases hd2 with ⟨k2, hk2⟩
  rcases hdA with ⟨kA, hkA⟩
  have hn4 : norm d * norm k2 = 4 := by
    have := congrArg norm hk2; rw [norm_mul, norm_ofInt] at this; exact this.symm
  have hnA : norm d * norm kA = norm A := by
    have := congrArg norm hkA; rw [norm_mul] at this; exact this.symm
  have hd_nn := norm_nonneg hP d
  have hk2_nn := norm_nonneg hP k2
  by_cases hd0 : norm d = 0
  · rw [hd0] at hn4; omega
  · by_cases hd1 : norm d = 1
    · exact (isUnitQ_iff_norm_eq_one hP d).mpr hd1
    · exfalso
      have hd_ge2 : 2 ≤ norm d := by omega
      by_cases hk2_0 : norm k2 = 0
      · rw [hk2_0] at hn4; omega
      · by_cases hd_gt4 : 5 ≤ norm d
        · have := Int.mul_le_mul hd_gt4 (by omega : 1 ≤ norm k2) (by decide) (by omega); omega
        · have hc : norm d = 2 ∨ norm d = 3 ∨ norm d = 4 := by omega
          rcases hc with h2 | h3 | h4
          · rw [h2] at hnA; omega
          · rw [h3] at hn4; omega
          · rw [h4] at hnA; omega

/-- **Theorem 1.6 (Unconditional)**: Unrestricted classical `α² - β³ = 1` over `ℤ[√-2]` and `ℤ[ω₁₁]`. -/
theorem thm6_classical_2_3_sqrt2_and_omega11 :
    (∀ {α β : ZSqrtNeg2}, α ≠ 0 → β ≠ 0 →
      (α ^ (2 : Nat) - β ^ (3 : Nat) = 1 ↔ ((α = ⟨3, 0⟩ ∨ α = ⟨-3, 0⟩) ∧ β = ⟨2, 0⟩))) ∧
    (∀ {α β : ZOmega11}, α ≠ 0 → β ≠ 0 →
      (α ^ (2 : Nat) - β ^ (3 : Nat) = 1 ↔
        (((α = ⟨3, 0⟩ ∨ α = ⟨-3, 0⟩) ∧ β = ⟨2, 0⟩) ∨
         ((α = ⟨13, 8⟩ ∨ α = ⟨-13, -8⟩) ∧ β = ⟨6, 2⟩) ∨
         ((α = ⟨21, -8⟩ ∨ α = ⟨-21, 8⟩) ∧ β = ⟨8, -2⟩)))) := by
  refine ⟨?_, ?_⟩
  · -- Part 1: ZSqrtNeg2
    intro α β hα hβ
    constructor
    · intro heq
      have hsigned : ofInt 1 * (α ^ (2 : Nat)) + ofInt (-1) * (β ^ (3 : Nat)) = 1 := by
        apply QInt.ext
        · have := congrArg QInt.re heq; simp at this ⊢; omega
        · have := congrArg QInt.im heq; simp at this ⊢; omega
      by_cases hβim : β.im ≠ 0
      · have hnr := (thm5_nonreal_cube_2_3_all_three.1 (.inl rfl) (.inr rfl) hα hβim).mp hsigned
        exact absurd hnr.1 (by decide)
      · have hβim0 : β.im = 0 := by omega
        let u := β.re
        have hβ_u : β = ⟨u, 0⟩ := QInt.ext rfl hβim0
        have hu_nz : u ≠ 0 := fun h0 => hβ (by rw [hβ_u, h0]; rfl)
        have him_sq0 : 2 * (α.re * α.im) = 0 := by
          have := congrArg QInt.im heq
          rw [hβ_u, pow_two, pow_three] at this; simp at this; grind
        have hprod0 : α.re * α.im = 0 := by omega
        rcases Int.mul_eq_zero.mp hprod0 with hre0 | him0
        · exfalso
          let a := α.im
          have hα_a : α = ⟨0, a⟩ := QInt.ext hre0 rfl
          have ha_nz : a ≠ 0 := fun h0 => hα (by rw [hα_a, h0]; rfl)
          have hcube : 1 + 2 * (a * a) = (-u) * (-u) * (-u) := by
            have := congrArg QInt.re heq
            rw [hα_a, hβ_u, pow_two, pow_three] at this; simp at this; grind
          let A : ZSqrtNeg2 := ⟨1, a⟩
          let B : ZSqrtNeg2 := ⟨1, -a⟩
          let C : ZSqrtNeg2 := ⟨-u, 0⟩
          have hC_nz : C ≠ 0 := fun h0 => hu_nz (by have := congrArg QInt.re h0; simp [C] at this; omega)
          have hAB : A * B = C ^ (3 : Nat) := by
            rw [pow_three]; apply QInt.ext <;> simp [A, B, C] <;> grind
          have hnA : norm A = 1 + 2 * (a * a) := by unfold norm; simp [A]; grind
          have hcop : IsCoprimeQ A B :=
            coprime_of_sum_two_odd_norm param_sqrt2
              (by apply QInt.ext <;> simp [A, B] <;> omega)
              (by rw [hnA]; omega)
          obtain ⟨γ1, _, hA_pow, _⟩ :=
            coprimeQ_mul_eq_odd_pow param_sqrt2 (m := 3) (by decide) (by decide) hcop hC_nz hAB
          have hre_γ : γ1.re * (γ1.re * γ1.re - 6 * (γ1.im * γ1.im)) = 1 := by
            have := congrArg QInt.re hA_pow
            rw [pow_three] at this; simp [A] at this; grind
          have him_γ : γ1.im * (3 * (γ1.re * γ1.re) - 2 * (γ1.im * γ1.im)) = a := by
            have := congrArg QInt.im hA_pow
            rw [pow_three] at this; simp [A] at this; grind
          have hu0_pm1 : γ1.re = 1 ∨ γ1.re = -1 := by
            let q := γ1.re * γ1.re - 6 * (γ1.im * γ1.im)
            have hq_nz : q ≠ 0 := fun h0 => by change γ1.re * q = 1 at hre_γ; rw [h0] at hre_γ; omega
            have hq2 := int_nz_sq_ge_one hq_nz
            have h1 : (γ1.re * γ1.re) * (q * q) = 1 := by
              have : (γ1.re * γ1.re) * (q * q) = (γ1.re * q) * (γ1.re * q) := by grind
              rw [this]; change (γ1.re * q) * (γ1.re * q) = 1; rw [hre_γ]; rfl
            have := Int.mul_le_mul_of_nonneg_left hq2 (int_sq_nonneg γ1.re)
            by_cases hge2 : 2 ≤ γ1.re
            · have := int_sq_ge_of_ge (by decide) hge2; omega
            · by_cases hle2 : γ1.re ≤ -2
              · have := int_sq_ge_of_le_neg (a := 2) (by decide) hle2; omega
              · have hc : γ1.re = -1 ∨ γ1.re = 0 ∨ γ1.re = 1 := by omega
                rcases hc with h | h | h
                · exact .inr h
                · rw [h] at hre_γ; omega
                · exact .inl h
          rcases hu0_pm1 with hu1 | hum1
          · rw [hu1] at hre_γ him_γ
            have hv0 : γ1.im = 0 := int_sq_eq_zero (by omega)
            rw [hv0] at him_γ; exact ha_nz him_γ.symm
          · rw [hum1] at hre_γ; omega
        · let v := α.re
          have hα_v : α = ⟨v, 0⟩ := QInt.ext rfl him0
          have hv_nz : v ≠ 0 := fun h0 => hα (by rw [hα_v, h0]; rfl)
          have hre_m : v * v - u * u * u = 1 := by
            have := congrArg QInt.re heq
            rw [hα_v, hβ_u, pow_two, pow_three] at this; simp at this; grind
          have ⟨hv3, hu2⟩ := rational_mordell_plus_one hu_nz hv_nz hre_m
          refine ⟨?_, by rw [hβ_u, hu2]⟩
          rcases hv3 with hv_p | hv_m
          · exact .inl (by rw [hα_v, hv_p])
          · exact .inr (by rw [hα_v, hv_m])
    · rintro ⟨rfl | rfl, rfl⟩ <;> decide
  · -- Part 2: ZOmega11
    intro α β hα hβ
    constructor
    · intro heq
      have hsigned : ofInt 1 * (α ^ (2 : Nat)) + ofInt (-1) * (β ^ (3 : Nat)) = 1 := by
        apply QInt.ext
        · have := congrArg QInt.re heq; simp at this ⊢; omega
        · have := congrArg QInt.im heq; simp at this ⊢; omega
      by_cases hβim : β.im ≠ 0
      · have hnr := (thm5_nonreal_cube_2_3_all_three.2.2 (.inl rfl) (.inr rfl) hα hβim).mp hsigned
        rcases hnr with ⟨_, ⟨hβ1, hα1⟩ | ⟨hβ2, hα2⟩⟩ | ⟨hbad, _⟩
        · right; left
          have hβ_eq : β = ⟨6, 2⟩ := by rw [hβ1]; rfl
          exact ⟨hα1, hβ_eq⟩
        · right; right
          have hβ_eq : β = ⟨8, -2⟩ := by rw [hβ2]; rfl
          exact ⟨hα2, hβ_eq⟩
        · exact absurd hbad (by decide)
      · have hβim0 : β.im = 0 := by omega
        let u := β.re
        have hβ_u : β = ⟨u, 0⟩ := QInt.ext rfl hβim0
        have hu_nz : u ≠ 0 := fun h0 => hβ (by rw [hβ_u, h0]; rfl)
        have him_sq0 : α.im * (2 * α.re + α.im) = 0 := by
          have := congrArg QInt.im heq
          rw [hβ_u, pow_two, pow_three] at this; simp at this; grind
        rcases Int.mul_eq_zero.mp him_sq0 with him0 | htr0
        · left
          let v := α.re
          have hα_v : α = ⟨v, 0⟩ := QInt.ext rfl him0
          have hv_nz : v ≠ 0 := fun h0 => hα (by rw [hα_v, h0]; rfl)
          have hre_m : v * v - u * u * u = 1 := by
            have := congrArg QInt.re heq
            rw [hα_v, hβ_u, pow_two, pow_three] at this; simp at this; grind
          have ⟨hv3, hu2⟩ := rational_mordell_plus_one hu_nz hv_nz hre_m
          refine ⟨?_, by rw [hβ_u, hu2]⟩
          rcases hv3 with hv_p | hv_m
          · exact .inl (by rw [hα_v, hv_p])
          · exact .inr (by rw [hα_v, hv_m])
        · exfalso
          let a := -α.re
          have hα_a : α = ⟨-a, 2 * a⟩ := QInt.ext (by dsimp [a]; omega) (by dsimp [a]; omega)
          have ha_nz : a ≠ 0 := fun h0 => hα (by rw [hα_a, h0]; simp; rfl)
          have hcube : 1 + 11 * (a * a) = (-u) * (-u) * (-u) := by
            have := congrArg QInt.re heq
            rw [hα_a, hβ_u, pow_two, pow_three] at this; simp at this; grind
          -- Parity mod 8: a must be even!
          have ha_even : a % 2 = 0 := by
            by_contra ha_odd
            have ha8 : (a * a) % 8 = 1 := by
              have h08 : 0 ≤ a % 8 ∧ a % 8 < 8 :=
                ⟨Int.emod_nonneg a (by decide), Int.emod_lt_of_pos a (by decide)⟩
              have hc : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
              have hm := Int.mul_emod a a 8
              rcases hc with h | h | h | h <;> rw [h] at hm <;> omega
            have hlhs8 : (1 + 11 * (a * a)) % 8 = 4 := by
              rw [Int.add_emod, Int.mul_emod 11, ha8]; decide
            let w := -u
            have hw8 : (w * w * w) % 8 ≠ 4 := by
              have h08 : 0 ≤ w % 8 ∧ w % 8 < 8 :=
                ⟨Int.emod_nonneg w (by decide), Int.emod_lt_of_pos w (by decide)⟩
              have hc : w % 8 = 0 ∨ w % 8 = 1 ∨ w % 8 = 2 ∨ w % 8 = 3 ∨
                        w % 8 = 4 ∨ w % 8 = 5 ∨ w % 8 = 6 ∨ w % 8 = 7 := by omega
              have hm1 := Int.mul_emod w w 8
              have hm2 := Int.mul_emod (w * w) w 8
              rcases hc with h | h | h | h | h | h | h | h <;> rw [h] at hm1 hm2 <;> omega
            dsimp [w] at hw8; rw [← hcube] at hw8; exact hw8 hlhs8
          let A : ZOmega11 := ⟨1 - a, 2 * a⟩
          let B : ZOmega11 := ⟨1 + a, -2 * a⟩
          let C : ZOmega11 := ⟨-u, 0⟩
          have hC_nz : C ≠ 0 := fun h0 => hu_nz (by have := congrArg QInt.re h0; simp [C] at this; omega)
          have hAB : A * B = C ^ (3 : Nat) := by
            rw [pow_three]; apply QInt.ext <;> simp [A, B, C] <;> grind
          have hnA : norm A = 1 + 11 * (a * a) := by unfold norm; simp [A]; grind
          have hcop : IsCoprimeQ A B :=
            coprime_of_sum_two_odd_norm param_omega11
              (by apply QInt.ext <;> simp [A, B] <;> omega)
              (by rw [hnA]; obtain ⟨a0, ha0⟩ : ∃ a0, a = 2 * a0 := ⟨a / 2, by omega⟩; rw [ha0]; grind)
          obtain ⟨γ1, _, hA_pow, _⟩ :=
            coprimeQ_mul_eq_odd_pow param_omega11 (m := 3) (by decide) (by decide) hcop hC_nz hAB
          let s := trace γ1
          let n := norm γ1
          have htrA : trace (γ1 ^ (3 : Nat)) = 2 := by
            rw [← hA_pow]; unfold trace; simp [A]; omega
          have hluc3 : s * (s * s - 3 * n) = 2 := by
            have htr3 := trace_pow_eq_lucasP γ1 3
            rw [htrA] at htr3
            have hluc_def : lucasP (trace γ1) (norm γ1) 3 =
                (trace γ1) * ((trace γ1) * (trace γ1) - (norm γ1) * 2) - (norm γ1) * (trace γ1) := rfl
            rw [hluc_def] at htr3
            dsimp [s, n]; grind
          have h4n : 4 * n = s * s + 11 * (γ1.im * γ1.im) := four_mul_norm γ1
          have h8 : s * (s * s - 33 * (γ1.im * γ1.im)) = 8 := by grind
          have hs_cases : s = 1 ∨ s = -1 ∨ s = 2 ∨ s = -2 := by
            let q := s * s - 3 * n
            have hsq_2 : s * q = 2 := hluc3
            have hq_nz : q ≠ 0 := fun h0 => by rw [h0] at hsq_2; omega
            have hq2 := int_nz_sq_ge_one hq_nz
            have hs2_le4 : s * s ≤ 4 := by
              have h4 : (s * s) * (q * q) = 4 := by
                have : (s * s) * (q * q) = (s * q) * (s * q) := by grind
                rw [this, hsq_2]; rfl
              have := Int.mul_le_mul_of_nonneg_left hq2 (int_sq_nonneg s)
              omega
            by_cases hge3 : 3 ≤ s
            · have := int_sq_ge_of_ge (by decide) hge3; omega
            · by_cases hle3 : s ≤ -3
              · have := int_sq_ge_of_le_neg (a := 3) (by decide) hle3; omega
              · have hc : s = -2 ∨ s = -1 ∨ s = 0 ∨ s = 1 ∨ s = 2 := by omega
                rcases hc with h | h | h | h | h
                · exact .inr (.inr (.inr h))
                · exact .inr (.inl h)
                · rw [h] at hsq_2; omega
                · exact .inl h
                · exact .inr (.inr (.inl h))
          have hv2_nn := int_sq_nonneg γ1.im
          rcases hs_cases with hs1 | hsm1 | hs2 | hsm2
          · rw [hs1] at h8; omega
          · rw [hsm1] at h8; omega
          · rw [hs2] at h8
            have hv0 : γ1.im = 0 := int_sq_eq_zero (by omega)
            have him3 : (γ1 ^ (3 : Nat)).im = 0 := by
              rw [pow_three]; simp [hv0]
            rw [← hA_pow] at him3; simp [A] at him3; omega
          · rw [hsm2] at h8; omega
    · rintro (⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) <;> decide

end EuclideanCatalan