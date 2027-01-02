module

@[expose] public section

/-!
# `EuclideanCatalan/Basic.lean`

Parametric arithmetic, norm-Euclidean division, Bézout GCD, primality of minimum-norm
non-unit divisors, and UFD coprime odd-power splitting for the three norm-Euclidean
imaginary quadratic integer rings `QInt t c` (`(t, c) ∈ {(0, 2), (1, 2), (1, 3)}`),
built 100% in dependency-free core Lean 4 (`v4.37.1`, `Init` only).
-/

macro "by_contra " h:ident : tactic => `(tactic| refine Classical.byContradiction (fun $h => ?_))

namespace EuclideanCatalan

/-! ### Section 1: Elementary Integer & Natural Helpers -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : (-x) * (-x) = x * x := by grind
    rw [← hm]; exact Int.mul_nonneg hn hn

theorem int_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h0 | h0 <;> exact h0

theorem int_nz_sq_ge_one {x : Int} (hx : x ≠ 0) : 1 ≤ x * x := by
  have hnn := int_sq_nonneg x
  have hnz : x * x ≠ 0 := fun h0 => hx (int_sq_eq_zero h0)
  omega

theorem int_sq_ge_of_ge {a x : Int} (ha : 0 ≤ a) (hx : a ≤ x) : a * a ≤ x * x :=
  Int.mul_le_mul hx hx ha (by omega)

theorem int_sq_ge_of_le_neg {a x : Int} (ha : 0 ≤ a) (hx : x ≤ -a) : a * a ≤ x * x := by
  have h1 : a ≤ -x := by omega
  have h2 : a * a ≤ (-x) * (-x) := Int.mul_le_mul h1 h1 ha (by omega)
  have hm : (-x) * (-x) = x * x := by grind
  rwa [hm] at h2

theorem int_sq_le_of_abs_le {x M : Int} (hM : 0 ≤ M) (hlo : -M ≤ x) (hhi : x ≤ M) :
    x * x ≤ M * M := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_le_mul hhi hhi hx hM
  · have hnx : 0 ≤ -x := by omega
    have hnhi : -x ≤ M := by omega
    have hmul : (-x) * (-x) ≤ M * M := Int.mul_le_mul hnhi hnhi hnx hM
    have hm : (-x) * (-x) = x * x := by grind
    rwa [hm] at hmul

theorem int_pow_pos {x : Int} (hx : 0 < x) : ∀ k : Nat, 0 < x ^ k
  | 0 => by simp
  | k + 1 => by rw [Int.pow_succ]; exact Int.mul_pos (int_pow_pos hx k) hx

theorem int_pow_ge_one {x : Int} (hx : 1 ≤ x) : ∀ k : Nat, 1 ≤ x ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]
    have ih := int_pow_ge_one hx k
    have := Int.mul_le_mul ih hx (by decide) (by omega)
    omega

theorem int_pow_ge_of_ge {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    have hpow_nn : 0 ≤ a ^ k := by
      induction k with
      | zero => simp
      | succ m ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih ha
    exact Int.mul_le_mul (int_pow_ge_of_ge ha hab k) hab ha (by
      have := int_pow_ge_of_ge ha hab k; omega)

theorem int_pow_add (x : Int) (a : Nat) : ∀ b : Nat, x ^ (a + b) = (x ^ a) * (x ^ b)
  | 0 => by simp
  | b + 1 => by rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, int_pow_add x a b]; grind

theorem int_one_pow : ∀ k : Nat, (1 : Int) ^ k = 1
  | 0 => rfl
  | k + 1 => by rw [Int.pow_succ, int_one_pow k]; rfl

theorem int_natAbs_sq (x : Int) : (x.natAbs : Int) * (x.natAbs : Int) = x * x := by
  by_cases h : 0 ≤ x
  · have hx : (x.natAbs : Int) = x := Int.ofNat_natAbs_of_nonneg h
    rw [hx]
  · have hx : (x.natAbs : Int) = -x := Int.ofNat_natAbs_of_nonpos (by omega)
    rw [hx]; grind

def IsNatPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
def IsSign (s : Int) : Prop := s = 1 ∨ s = -1

/-- Every natural number `n ≥ 2` admits a prime divisor `p`. -/
theorem exists_prime_factor : ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsNatPrime p ∧ p ∣ n
  | n, hn => by
    by_cases hp : ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, hp⟩, ⟨1, by omega⟩⟩
    · have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        by_contra hno
        apply hp
        intro d hd
        by_contra hne
        exact hno ⟨d, hd, fun h1 => hne (.inl h1), fun h2 => hne (.inr h2)⟩
      rcases hex with ⟨d, hdn, hd1, hdn_ne⟩
      have hd_pos : 0 < d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        rw [hd0] at hdn; rcases hdn with ⟨k, hk⟩; omega
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
      have hd2 : 2 ≤ d := by omega
      have hd_lt : d < n := by omega
      obtain ⟨p, hprime, hpd⟩ := exists_prime_factor d hd2
      exact ⟨p, hprime, Nat.dvd_trans hpd hdn⟩
termination_by n => n

/-- Every odd integer `2 * r + 1` (`r ≥ 1`) has an odd prime factor `p ≥ 3`. -/
theorem exists_odd_prime_factor {r : Nat} (hr : 1 ≤ r) :
    ∃ p m : Nat, IsNatPrime p ∧ 3 ≤ p ∧ p % 2 = 1 ∧ 1 ≤ m ∧ 2 * r + 1 = p * m := by
  obtain ⟨p, hp, ⟨m, hm⟩⟩ := exists_prime_factor (2 * r + 1) (by omega)
  have hp_ne2 : p ≠ 2 := by
    intro h2; rw [h2] at hm; omega
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hp_odd : p % 2 = 1 := by
    by_contra hev
    have h2p : 2 ∣ p := ⟨p / 2, by omega⟩
    rcases hp.2 2 h2p with h | h <;> omega
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this, Nat.mul_zero] at hm; omega
  exact ⟨p, m, hp, hp3, hp_odd, hm1, hm⟩

/-- Extract `2`-adic valuation `n = 2^e * q` with `q` odd (`n ≥ 1`). -/
theorem extract_pow2_nat : ∀ n : Nat, 1 ≤ n → ∃ e q : Nat, n = (2 ^ e) * q ∧ q % 2 = 1
  | n, hn => by
    by_cases hodd : n % 2 = 1
    · exact ⟨0, n, by simp, hodd⟩
    · have hhalf : 1 ≤ n / 2 ∧ n / 2 < n := by omega
      obtain ⟨e, q, heq, hq⟩ := extract_pow2_nat (n / 2) hhalf.1
      refine ⟨e + 1, q, ?_, hq⟩
      have hn2 : n = 2 * (n / 2) := by omega
      rw [hn2, heq, Nat.pow_succ]; grind
termination_by n => n

/-- Bézout lemma on `Nat`: `Nat.Coprime a b` implies `a ∣ c` from `a ∣ b * c`. -/
theorem nat_coprime_dvd_of_dvd_mul {a b c : Nat} (hcop : Nat.Coprime a b) (hd : a ∣ b * c) :
    a ∣ c := by
  have hg : Nat.gcd (a * c) (b * c) = c := by
    rw [Nat.gcd_mul_right]
    change Nat.gcd a b * c = c
    rw [hcop, Nat.one_mul]
  rw [← hg]
  exact Nat.dvd_gcd (Nat.dvd_mul_right a c) hd

/-! ### Section 2: Parametric Quadratic Integer Ring `QInt t c` -/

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

@[ext]
theorem ext {t c : Int} {x y : QInt t c} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

@[simp] theorem ofNat_re {t c : Int} (n : Nat) : (OfNat.ofNat n : QInt t c).re = Int.ofNat n := rfl
@[simp] theorem ofNat_im {t c : Int} (n : Nat) : (OfNat.ofNat n : QInt t c).im = 0 := rfl
@[simp] theorem zero_re {t c : Int} : (0 : QInt t c).re = 0 := rfl
@[simp] theorem zero_im {t c : Int} : (0 : QInt t c).im = 0 := rfl
@[simp] theorem one_re {t c : Int} : (1 : QInt t c).re = 1 := rfl
@[simp] theorem one_im {t c : Int} : (1 : QInt t c).im = 0 := rfl
@[simp] theorem ofInt_re {t c : Int} (n : Int) : (ofInt n : QInt t c).re = n := rfl
@[simp] theorem ofInt_im {t c : Int} (n : Int) : (ofInt n : QInt t c).im = 0 := rfl
@[simp] theorem gen_re {t c : Int} : (gen : QInt t c).re = 0 := rfl
@[simp] theorem gen_im {t c : Int} : (gen : QInt t c).im = 1 := rfl
@[simp] theorem add_re {t c : Int} (x y : QInt t c) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im {t c : Int} (x y : QInt t c) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re {t c : Int} (x : QInt t c) : (-x).re = -x.re := rfl
@[simp] theorem neg_im {t c : Int} (x : QInt t c) : (-x).im = -x.im := rfl
@[simp] theorem sub_re {t c : Int} (x y : QInt t c) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im {t c : Int} (x y : QInt t c) : (x - y).im = x.im - y.im := rfl
@[simp] theorem mul_re {t c : Int} (x y : QInt t c) :
    (x * y).re = x.re * y.re - c * x.im * y.im := rfl
@[simp] theorem mul_im {t c : Int} (x y : QInt t c) :
    (x * y).im = x.re * y.im + x.im * y.re + t * x.im * y.im := rfl
@[simp] theorem conj_re {t c : Int} (x : QInt t c) : (conj x).re = x.re + t * x.im := rfl
@[simp] theorem conj_im {t c : Int} (x : QInt t c) : (conj x).im = -x.im := rfl
@[simp] theorem pow_zero {t c : Int} (x : QInt t c) : x ^ (0 : Nat) = 1 := rfl
@[simp] theorem pow_succ {t c : Int} (x : QInt t c) (k : Nat) : x ^ (k + 1) = (x ^ k) * x := rfl

theorem one_mul {t c : Int} (x : QInt t c) : 1 * x = x := by apply ext <;> simp
theorem mul_one {t c : Int} (x : QInt t c) : x * 1 = x := by apply ext <;> simp
theorem zero_mul {t c : Int} (x : QInt t c) : 0 * x = 0 := by apply ext <;> simp
theorem mul_zero {t c : Int} (x : QInt t c) : x * 0 = 0 := by apply ext <;> simp

theorem pow_one {t c : Int} (x : QInt t c) : x ^ (1 : Nat) = x := one_mul x
theorem pow_two {t c : Int} (x : QInt t c) : x ^ (2 : Nat) = x * x := by
  change ((1 : QInt t c) * x) * x = x * x; rw [one_mul]
theorem pow_three {t c : Int} (x : QInt t c) : x ^ (3 : Nat) = x * x * x := by
  change (((1 : QInt t c) * x) * x) * x = x * x * x; rw [one_mul]

theorem add_comm {t c : Int} (x y : QInt t c) : x + y = y + x := by apply ext <;> simp <;> omega
theorem add_assoc {t c : Int} (x y z : QInt t c) : x + y + z = x + (y + z) := by
  apply ext <;> simp <;> omega
theorem zero_add {t c : Int} (x : QInt t c) : 0 + x = x := by apply ext <;> simp
theorem add_zero {t c : Int} (x : QInt t c) : x + 0 = x := by apply ext <;> simp
theorem add_neg_cancel {t c : Int} (x : QInt t c) : x + (-x) = 0 := by
  apply ext <;> simp <;> omega
theorem sub_self {t c : Int} (x : QInt t c) : x - x = 0 := by apply ext <;> simp

theorem mul_comm {t c : Int} (x y : QInt t c) : x * y = y * x := by
  apply ext <;> simp <;> grind
theorem mul_assoc {t c : Int} (x y z : QInt t c) : x * y * z = x * (y * z) := by
  apply ext <;> simp <;> grind
theorem left_distrib {t c : Int} (x y z : QInt t c) : x * (y + z) = x * y + x * z := by
  apply ext <;> simp <;> grind
theorem right_distrib {t c : Int} (x y z : QInt t c) : (x + y) * z = x * z + y * z := by
  apply ext <;> simp <;> grind
theorem mul_sub {t c : Int} (x y z : QInt t c) : x * (y - z) = x * y - x * z := by
  apply ext <;> simp <;> grind
theorem sub_mul {t c : Int} (x y z : QInt t c) : (x - y) * z = x * z - y * z := by
  apply ext <;> simp <;> grind
theorem neg_mul {t c : Int} (x y : QInt t c) : (-x) * y = -(x * y) := by
  apply ext <;> simp <;> grind
theorem mul_neg {t c : Int} (x y : QInt t c) : x * (-y) = -(x * y) := by
  apply ext <;> simp <;> grind
theorem neg_neg {t c : Int} (x : QInt t c) : -(-x) = x := by apply ext <;> simp

theorem ofInt_add {t c : Int} (a b : Int) : (ofInt (a + b) : QInt t c) = ofInt a + ofInt b := by
  apply ext <;> simp
theorem ofInt_sub {t c : Int} (a b : Int) : (ofInt (a - b) : QInt t c) = ofInt a - ofInt b := by
  apply ext <;> simp
theorem ofInt_neg {t c : Int} (a : Int) : (ofInt (-a) : QInt t c) = -ofInt a := by
  apply ext <;> simp
theorem ofInt_mul {t c : Int} (a b : Int) : (ofInt (a * b) : QInt t c) = ofInt a * ofInt b := by
  apply ext <;> simp
theorem ofInt_pow {t c : Int} (a : Int) : ∀ k : Nat, (ofInt (a ^ k) : QInt t c) = (ofInt a) ^ k
  | 0 => by apply ext <;> simp
  | k + 1 => by rw [Int.pow_succ, ofInt_mul, ofInt_pow a k, pow_succ]

theorem one_pow {t c : Int} : ∀ k : Nat, (1 : QInt t c) ^ k = 1
  | 0 => rfl
  | k + 1 => by rw [pow_succ, one_pow k, one_mul]

theorem mul_pow {t c : Int} (x y : QInt t c) : ∀ k : Nat, (x * y) ^ k = x ^ k * y ^ k
  | 0 => by apply ext <;> simp
  | k + 1 => by rw [pow_succ, pow_succ, pow_succ, mul_pow x y k]; apply ext <;> simp <;> grind

theorem pow_add {t c : Int} (x : QInt t c) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by simp [mul_one]
  | n + 1 => by rw [Nat.add_succ, pow_succ, pow_succ, pow_add x m n, mul_assoc]

theorem pow_mul {t c : Int} (x : QInt t c) (m : Nat) : ∀ n : Nat, x ^ (m * n) = (x ^ m) ^ n
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, pow_add, pow_succ, pow_mul x m n]

theorem neg_one_mul {t c : Int} (x : QInt t c) : ofInt (-1) * x = -x := by
  apply ext <;> simp <;> grind

theorem neg_pow_even {t c : Int} (x : QInt t c) : ∀ k : Nat, (-x) ^ (2 * k) = x ^ (2 * k)
  | 0 => rfl
  | k + 1 => by
    have hs : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hs, pow_add (-x) (2 * k) 2, pow_add x (2 * k) 2, neg_pow_even x k, pow_two, pow_two]
    apply ext <;> simp <;> grind

theorem neg_pow_odd {t c : Int} (x : QInt t c) (k : Nat) :
    (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
  rw [pow_succ, neg_pow_even x k, pow_succ, mul_neg]

theorem conj_add {t c : Int} (x y : QInt t c) : conj (x + y) = conj x + conj y := by
  apply ext <;> simp <;> grind
theorem conj_sub {t c : Int} (x y : QInt t c) : conj (x - y) = conj x - conj y := by
  apply ext <;> simp <;> grind
theorem conj_neg {t c : Int} (x : QInt t c) : conj (-x) = -conj x := by
  apply ext <;> simp <;> grind
theorem conj_mul {t c : Int} (x y : QInt t c) : conj (x * y) = conj x * conj y := by
  apply ext <;> simp <;> grind
theorem conj_conj {t c : Int} (x : QInt t c) : conj (conj x) = x := by
  apply ext <;> simp <;> grind
theorem conj_ofInt {t c : Int} (n : Int) : conj (ofInt n : QInt t c) = ofInt n := by
  apply ext <;> simp
theorem conj_pow {t c : Int} (x : QInt t c) : ∀ k : Nat, conj (x ^ k) = (conj x) ^ k
  | 0 => by apply ext <;> simp
  | k + 1 => by rw [pow_succ, conj_mul, conj_pow x k, pow_succ]

theorem mul_conj {t c : Int} (x : QInt t c) : x * conj x = ofInt (norm x) := by
  apply ext <;> simp [norm] <;> grind

theorem add_conj {t c : Int} (x : QInt t c) : x + conj x = ofInt (trace x) := by
  apply ext <;> simp [trace] <;> omega

theorem norm_mul {t c : Int} (x y : QInt t c) : norm (x * y) = norm x * norm y := by
  unfold norm; simp; grind

theorem norm_conj {t c : Int} (x : QInt t c) : norm (conj x) = norm x := by
  unfold norm; simp; grind

theorem norm_neg {t c : Int} (x : QInt t c) : norm (-x) = norm x := by
  unfold norm; simp; grind

theorem norm_ofInt {t c : Int} (n : Int) : norm (ofInt n : QInt t c) = n * n := by
  unfold norm; simp

@[simp] theorem norm_zero {t c : Int} : norm (0 : QInt t c) = 0 := by
  unfold norm; simp

@[simp] theorem norm_one {t c : Int} : norm (1 : QInt t c) = 1 := by
  unfold norm; simp

@[simp] theorem norm_neg_one {t c : Int} : norm (-1 : QInt t c) = 1 := by
  unfold norm; simp

theorem neg_one_mul_neg_one {t c : Int} : (-1 : QInt t c) * (-1) = 1 := by
  apply ext <;> simp

theorem norm_pow {t c : Int} (x : QInt t c) : ∀ k : Nat, norm (x ^ k) = (norm x) ^ k
  | 0 => by simp [norm]
  | k + 1 => by rw [pow_succ, norm_mul, norm_pow x k, Int.pow_succ]

theorem four_mul_norm {t c : Int} (x : QInt t c) :
    4 * norm x = (trace x) * (trace x) + (4 * c - t * t) * (x.im * x.im) := by
  unfold norm trace; grind

end QInt

open QInt

abbrev ZSqrtNeg2 := QInt 0 2
abbrev ZOmega7   := QInt 1 2
abbrev ZOmega11  := QInt 1 3

def IsThreeRingParam (t c : Int) : Prop :=
  (t = 0 ∧ c = 2) ∨ (t = 1 ∧ c = 2) ∨ (t = 1 ∧ c = 3)

theorem disc_bounds_of_param {t c : Int} (hP : IsThreeRingParam t c) :
    7 ≤ 4 * c - t * t ∧ 4 * c - t * t ≤ 11 := by
  rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem norm_nonneg {t c : Int} (hP : IsThreeRingParam t c) (x : QInt t c) : 0 ≤ norm x := by
  have hD := disc_bounds_of_param hP
  have h4 := four_mul_norm x
  have h1 := int_sq_nonneg (trace x)
  have h2 := Int.mul_nonneg (by omega : 0 ≤ 4 * c - t * t) (int_sq_nonneg x.im)
  omega

theorem norm_eq_zero_iff {t c : Int} (hP : IsThreeRingParam t c) (x : QInt t c) :
    norm x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    have hD := disc_bounds_of_param hP
    have h4 := four_mul_norm x
    have h1 := int_sq_nonneg (trace x)
    have h2 := int_sq_nonneg x.im
    have him2_0 : x.im * x.im = 0 := by
      by_contra hne
      have : 1 ≤ x.im * x.im := by omega
      have := Int.mul_le_mul (by omega : 7 ≤ 4 * c - t * t) this (by decide) (by omega)
      omega
    have him0 : x.im = 0 := int_sq_eq_zero him2_0
    have htr0 : trace x = 0 := int_sq_eq_zero (by rw [him2_0] at h4; omega)
    apply QInt.ext
    · unfold trace at htr0; rw [him0] at htr0; simp; omega
    · simpa using him0
  · rintro rfl; exact norm_zero

theorem norm_pos {t c : Int} (hP : IsThreeRingParam t c) {x : QInt t c} (hx : x ≠ 0) :
    1 ≤ norm x := by
  have hnn := norm_nonneg hP x
  have hnz : norm x ≠ 0 := fun h0 => hx ((norm_eq_zero_iff hP x).mp h0)
  omega

theorem mul_eq_zero {t c : Int} (hP : IsThreeRingParam t c) {x y : QInt t c}
    (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have hn : norm x * norm y = 0 := by rw [← norm_mul, h, norm_zero]
  rcases Int.mul_eq_zero.mp hn with hx | hy
  · exact .inl ((norm_eq_zero_iff hP x).mp hx)
  · exact .inr ((norm_eq_zero_iff hP y).mp hy)

theorem mul_left_cancel {t c : Int} (hP : IsThreeRingParam t c) {a x y : QInt t c}
    (ha : a ≠ 0) (h : a * x = a * y) : x = y := by
  have hsub : a * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  rcases mul_eq_zero hP hsub with hbad | hxy
  · exact absurd hbad ha
  · apply QInt.ext
    · have := congrArg QInt.re hxy; simp at this; omega
    · have := congrArg QInt.im hxy; simp at this; omega

theorem pow_ne_zero {t c : Int} (hP : IsThreeRingParam t c) {x : QInt t c}
    (hx : x ≠ 0) (k : Nat) : x ^ k ≠ 0 := by
  intro h0
  have hn : (norm x) ^ k = 0 := by rw [← norm_pow, h0, norm_zero]
  have hx_pos : (0 : Int) < norm x := by have := norm_pos hP hx; omega
  have hp := int_pow_pos hx_pos k
  omega

/-! ### Section 3: Unit Group `O_dˣ = {±1}` & Norm-Euclidean Division (Theorem 1) -/

theorem norm_eq_one_iff_pm_one {t c : Int} (hP : IsThreeRingParam t c) (u : QInt t c) :
    norm u = 1 ↔ (u = 1 ∨ u = -1) := by
  constructor
  · intro hn1
    have hD := disc_bounds_of_param hP
    have h4 := four_mul_norm u
    rw [hn1] at h4
    have h1 := int_sq_nonneg (trace u)
    have h2 := int_sq_nonneg u.im
    have him2_0 : u.im * u.im = 0 := by
      by_contra hne
      have : 1 ≤ u.im * u.im := by omega
      have := Int.mul_le_mul (by omega : 7 ≤ 4 * c - t * t) this (by decide) (by omega)
      omega
    have him0 : u.im = 0 := int_sq_eq_zero him2_0
    have hre2 : u.re * u.re = 1 := by unfold norm at hn1; rw [him0] at hn1; omega
    have hfac : (u.re - 1) * (u.re + 1) = 0 := by grind
    rcases Int.mul_eq_zero.mp hfac with hp1 | hm1
    · left; apply QInt.ext <;> simp <;> omega
    · right; apply QInt.ext <;> simp <;> omega
  · rintro (rfl | rfl)
    · exact norm_one
    · exact norm_neg_one

theorem isUnitQ_iff_norm_eq_one {t c : Int} (hP : IsThreeRingParam t c) (u : QInt t c) :
    IsUnitQ u ↔ norm u = 1 := by
  constructor
  · rintro ⟨v, huv⟩
    have hn : norm u * norm v = 1 := by rw [← norm_mul, huv, norm_one]
    have hu_nn := norm_nonneg hP u
    have hv_nn := norm_nonneg hP v
    by_cases hu0 : norm u = 0
    · rw [hu0] at hn; omega
    · by_cases hu2 : 2 ≤ norm u
      · by_cases hv0 : norm v = 0
        · rw [hv0] at hn; omega
        · have hv1 : 1 ≤ norm v := by omega
          have := Int.mul_le_mul hu2 hv1 (by omega) (by omega); omega
      · omega
  · intro hn1
    rcases (norm_eq_one_iff_pm_one hP u).mp hn1 with rfl | rfl
    · exact ⟨1, one_mul 1⟩
    · exact ⟨-1, by apply QInt.ext <;> simp⟩

theorem isUnitQ_iff_pm_one {t c : Int} (hP : IsThreeRingParam t c) (u : QInt t c) :
    IsUnitQ u ↔ (u = 1 ∨ u = -1) :=
  Iff.trans (isUnitQ_iff_norm_eq_one hP u) (norm_eq_one_iff_pm_one hP u)

theorem norm_ge_two_of_nonunit {t c : Int} (hP : IsThreeRingParam t c)
    {x : QInt t c} (hx : x ≠ 0) (hnu : ¬IsUnitQ x) : 2 ≤ norm x := by
  have h1 := norm_pos hP hx
  have hne1 : norm x ≠ 1 := fun h => hnu ((isUnitQ_iff_norm_eq_one hP x).mpr h)
  omega

theorem omega11_norm_ne_two (x : ZOmega11) : norm x ≠ 2 := by
  intro h2
  have h4 := four_mul_norm x
  rw [h2] at h4
  change 8 = (trace x) * (trace x) + 11 * (x.im * x.im) at h4
  have h1 := int_sq_nonneg (trace x)
  have h2sq := int_sq_nonneg x.im
  by_cases him0 : x.im = 0
  · rw [him0] at h4; simp at h4
    unfold trace at h4; rw [him0] at h4; simp at h4
    have : 2 * (x.re * x.re) = 4 := by grind
    have hre2 : x.re * x.re = 2 := by omega
    by_cases hge2 : 2 ≤ x.re
    · have := int_sq_ge_of_ge (by decide) hge2; omega
    · by_cases hle2 : x.re ≤ -2
      · have := int_sq_ge_of_le_neg (a := 2) (by decide) hle2; omega
      · have hc : x.re = -1 ∨ x.re = 0 ∨ x.re = 1 := by omega
        rcases hc with h | h | h <;> rw [h] at hre2 <;> omega
  · have := int_nz_sq_ge_one him0; omega

/-- Nearest-integer rounding helper: for `M ≥ 1` and any `X : Int`, there exists `q : Int`
    such that `(2 * (X - M * q))² ≤ M²` (i.e. `4 * (X - M * q)² ≤ M²`). -/
theorem nearest_int_quot (X M : Int) (hM : 1 ≤ M) :
    ∃ q : Int, 4 * ((X - M * q) * (X - M * q)) ≤ M * M := by
  let q := (2 * X + M) / (2 * M)
  refine ⟨q, ?_⟩
  have h2M : 0 < 2 * M := by omega
  have hdiv := Int.mul_ediv_add_emod (2 * X + M) (2 * M)
  have hmod_nn := Int.emod_nonneg (2 * X + M) (by omega : 2 * M ≠ 0)
  have hmod_lt := Int.emod_lt_of_pos (2 * X + M) h2M
  let rem := (2 * X + M) % (2 * M)
  have hdiff : 2 * (X - M * q) = rem - M := by dsimp [q, rem]; grind
  have habs_sq := int_sq_le_of_abs_le (x := 2 * (X - M * q)) (M := M) (by omega)
    (by omega) (by omega)
  have h4 : (2 * (X - M * q)) * (2 * (X - M * q)) = 4 * ((X - M * q) * (X - M * q)) := by grind
  rwa [h4] at habs_sq

/-- Centered trace-rounding helper: for `M ≥ 1` and `S : Int`, there exists `q : Int`
    such that `(S - 2 * M * q)² ≤ M²`. -/
theorem nearest_even_quot (S M : Int) (hM : 1 ≤ M) :
    ∃ q : Int, (S - 2 * M * q) * (S - 2 * M * q) ≤ M * M := by
  let q := (S + M) / (2 * M)
  refine ⟨q, ?_⟩
  have h2M : 0 < 2 * M := by omega
  have hdiv := Int.mul_ediv_add_emod (S + M) (2 * M)
  have hmod_nn := Int.emod_nonneg (S + M) (by omega : 2 * M ≠ 0)
  have hmod_lt := Int.emod_lt_of_pos (S + M) h2M
  let rem := (S + M) % (2 * M)
  have hdiff : S - 2 * M * q = rem - M := by dsimp [q, rem]; grind
  exact int_sq_le_of_abs_le (x := S - 2 * M * q) (M := M) (by omega) (by omega) (by omega)

/-- **Quantitative Centered Norm-Euclidean Bound (`15/16`)** across all three rings
    `IsThreeRingParam t c`: produces quotient `κ` and remainder `ρ` satisfying `0 ≤ norm ρ`,
    `16 * norm ρ ≤ 15 * norm β`, and hence `norm ρ < norm β`. -/
theorem euclidean_div_fifteen_sixteenths {t c : Int} (hP : IsThreeRingParam t c)
    (α β : QInt t c) (hβ : β ≠ 0) :
    ∃ κ ρ : QInt t c, α = β * κ + ρ ∧ 0 ≤ norm ρ ∧
      16 * norm ρ ≤ 15 * norm β ∧ norm ρ < norm β := by
  let M := norm β
  have hM : 1 ≤ M := norm_pos hP hβ
  let γ := α * conj β
  obtain ⟨q1, hq1⟩ := nearest_int_quot γ.im M hM
  let r1 := γ.im - M * q1
  obtain ⟨q0, hq0⟩ := nearest_even_quot (2 * γ.re + t * r1) M hM
  let κ : QInt t c := ⟨q0, q1⟩
  let ρ : QInt t c := α - β * κ
  have hdiv : α = β * κ + ρ := by
    dsimp [ρ]; apply QInt.ext <;> simp <;> omega
  have hρβ : ρ * conj β = ⟨γ.re - M * q0, r1⟩ := by
    have h1 : ρ * conj β = α * conj β - (β * conj β) * κ := by
      dsimp [ρ]; rw [sub_mul, mul_assoc, mul_comm κ (conj β), ← mul_assoc]
    rw [h1, mul_conj β]
    apply QInt.ext <;> simp [γ, M, κ, r1] <;> grind
  have h16_id : 16 * M * norm ρ =
      4 * ((2 * γ.re + t * r1 - 2 * M * q0) * (2 * γ.re + t * r1 - 2 * M * q0)) +
      (4 * c - t * t) * (4 * (r1 * r1)) := by
    have hnm : norm (ρ * conj β) = norm ρ * M := by rw [norm_mul, norm_conj]
    have h4 := four_mul_norm (ρ * conj β)
    rw [hnm, hρβ] at h4
    unfold trace at h4; simp at h4
    grind
  have hD := disc_bounds_of_param hP
  have hterm1 : 4 * ((2 * γ.re + t * r1 - 2 * M * q0) * (2 * γ.re + t * r1 - 2 * M * q0)) ≤
      4 * (M * M) := Int.mul_le_mul_of_nonneg_left hq0 (by decide)
  have hterm2 : (4 * c - t * t) * (4 * (r1 * r1)) ≤ 11 * (M * M) :=
    Int.mul_le_mul hD.2 hq1 (by have := int_sq_nonneg r1; omega) (by decide)
  have h15M : 16 * M * norm ρ ≤ 15 * (M * M) := by omega
  have hle15 : 16 * norm ρ ≤ 15 * M := by
    by_contra hgt
    have hge1 : 15 * M + 1 ≤ 16 * norm ρ := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hge1 (by omega : 0 ≤ M)
    have h_lhs : M * (15 * M + 1) = 15 * (M * M) + M := by grind
    have h_rhs : M * (16 * norm ρ) = 16 * M * norm ρ := by grind
    omega
  refine ⟨κ, ρ, hdiv, norm_nonneg hP ρ, hle15, by omega⟩

/-- **Norm-Euclidean Division Algorithm** across all three rings `IsThreeRingParam t c`,
    guaranteeing a remainder `ρ` of nonnegative norm strictly below the divisor norm. -/
theorem euclidean_div {t c : Int} (hP : IsThreeRingParam t c)
    (α β : QInt t c) (hβ : β ≠ 0) :
    ∃ κ ρ : QInt t c, α = β * κ + ρ ∧ 0 ≤ norm ρ ∧ norm ρ < norm β := by
  obtain ⟨κ, ρ, hdiv, hnn, _, hlt⟩ := euclidean_div_fifteen_sixteenths hP α β hβ
  exact ⟨κ, ρ, hdiv, hnn, hlt⟩

/-- **Theorem 1.1 (Unconditional)**: Norm multiplicativity, units `{±1}`, and Euclidean division
    guaranteeing `0 ≤ norm ρ ∧ norm ρ < norm β` (derived from `euclidean_div_fifteen_sixteenths`). -/
theorem thm1_norm_euclidean_and_units {t c : Int} (hP : IsThreeRingParam t c) :
    (∀ x y : QInt t c, norm (x * y) = norm x * norm y) ∧
    (∀ u : QInt t c, IsUnitQ u ↔ (u = 1 ∨ u = -1)) ∧
    (∀ α β : QInt t c, β ≠ 0 → ∃ κ ρ : QInt t c, α = β * κ + ρ ∧ 0 ≤ norm ρ ∧ norm ρ < norm β) :=
  ⟨norm_mul, isUnitQ_iff_pm_one hP, euclidean_div hP⟩

/-! ### Section 4: Bézout Extended GCD & Unique Factorization Power Splitting in `QInt t c` -/

theorem dvdQ_refl {t c : Int} (x : QInt t c) : DvdQ x x := ⟨1, (mul_one x).symm⟩

theorem dvdQ_trans {t c : Int} {a b d : QInt t c} (h1 : DvdQ a b) (h2 : DvdQ b d) : DvdQ a d := by
  rcases h1 with ⟨k1, rfl⟩; rcases h2 with ⟨k2, rfl⟩; exact ⟨k1 * k2, by rw [mul_assoc]⟩

theorem dvdQ_add {t c : Int} {d a b : QInt t c} (ha : DvdQ d a) (hb : DvdQ d b) : DvdQ d (a + b) := by
  rcases ha with ⟨ka, rfl⟩; rcases hb with ⟨kb, rfl⟩; exact ⟨ka + kb, (left_distrib d ka kb).symm⟩

theorem dvdQ_sub {t c : Int} {d a b : QInt t c} (ha : DvdQ d a) (hb : DvdQ d b) : DvdQ d (a - b) := by
  rcases ha with ⟨ka, rfl⟩; rcases hb with ⟨kb, rfl⟩; exact ⟨ka - kb, (mul_sub d ka kb).symm⟩

theorem dvdQ_mul_left {t c : Int} (k : QInt t c) {d a : QInt t c} (ha : DvdQ d a) : DvdQ d (k * a) := by
  rcases ha with ⟨ka, rfl⟩; exact ⟨k * ka, by rw [← mul_assoc, mul_comm k d, mul_assoc]⟩

theorem dvdQ_mul_right {t c : Int} (k : QInt t c) {d a : QInt t c} (ha : DvdQ d a) : DvdQ d (a * k) := by
  rw [mul_comm]; exact dvdQ_mul_left k ha

/-- Extended Euclidean Bézout GCD in `QInt t c`: returns `g` dividing `a` and `b`
    together with `u, v` satisfying `u * a + v * b = g`. -/
theorem bezoutQ {t c : Int} (hP : IsThreeRingParam t c) :
    ∀ a b : QInt t c, ∃ g u v : QInt t c, DvdQ g a ∧ DvdQ g b ∧ u * a + v * b = g
  | a, b => by
    by_cases hb0 : b = 0
    · subst hb0
      exact ⟨a, 1, 0, dvdQ_refl a, ⟨0, (mul_zero a).symm⟩,
        by rw [one_mul, zero_mul, add_zero]⟩
    · obtain ⟨κ, ρ, hdiv, hρ_nn, hρ_lt⟩ := euclidean_div hP a b hb0
      have hnb_nn := norm_nonneg hP b
      have h_measure : (norm ρ).toNat < (norm b).toNat := by omega
      obtain ⟨g, u1, v1, hgb, hgρ, hbez⟩ := bezoutQ hP b ρ
      have hga : DvdQ g a := by
        rw [hdiv]; exact dvdQ_add (dvdQ_mul_right κ hgb) hgρ
      refine ⟨g, v1, u1 - v1 * κ, hga, hgb, ?_⟩
      have hρ_eq : ρ = a - b * κ := by
        rw [hdiv]; apply QInt.ext <;> simp <;> omega
      rw [hρ_eq] at hbez
      have hid : (u1 - v1 * κ) * b + v1 * a = u1 * b + v1 * (a - b * κ) := by
        apply QInt.ext <;> simp <;> grind
      rw [add_comm, hid, hbez]
termination_by _ b => (norm b).toNat

theorem isCoprimeQ_symm {t c : Int} {a b : QInt t c} (h : IsCoprimeQ a b) : IsCoprimeQ b a := by
  rcases h with ⟨u, v, huv⟩; exact ⟨v, u, by rw [add_comm, huv]⟩

theorem isCoprimeQ_iff_no_common_nonunit {t c : Int} (hP : IsThreeRingParam t c)
    (a b : QInt t c) :
    IsCoprimeQ a b ↔ ∀ d : QInt t c, DvdQ d a → DvdQ d b → IsUnitQ d := by
  constructor
  · rintro ⟨u, v, huv⟩ d hda hdb
    have hd1 : DvdQ d 1 := by
      rw [← huv]; exact dvdQ_add (dvdQ_mul_left u hda) (dvdQ_mul_left v hdb)
    rcases hd1 with ⟨w, hw⟩; exact ⟨w, hw.symm⟩
  · intro hno
    obtain ⟨g, u, v, hga, hgb, hbez⟩ := bezoutQ hP a b
    obtain ⟨winv, hwinv⟩ := hno g hga hgb
    refine ⟨winv * u, winv * v, ?_⟩
    have : (winv * u) * a + (winv * v) * b = winv * (u * a + v * b) := by
      apply QInt.ext <;> simp <;> grind
    rw [this, hbez, mul_comm, hwinv]

theorem coprimeQ_dvd_of_dvd_mul {t c : Int} (_hP : IsThreeRingParam t c)
    {a b d : QInt t c} (hcop : IsCoprimeQ a b) (hd : DvdQ a (b * d)) : DvdQ a d := by
  rcases hcop with ⟨u, v, huv⟩
  rcases hd with ⟨k, hk⟩
  refine ⟨u * d + v * k, ?_⟩
  calc
    d = 1 * d := (one_mul d).symm
    _ = (u * a + v * b) * d := by rw [huv]
    _ = (u * a) * d + (v * b) * d := right_distrib _ _ _
    _ = a * (u * d) + v * (b * d) := by
      rw [mul_comm u a, mul_assoc a u d, mul_assoc v b d]
    _ = a * (u * d) + a * (v * k) := by
      rw [hk, ← mul_assoc v a k, mul_comm v a, mul_assoc a v k]
    _ = a * (u * d + v * k) := (left_distrib _ _ _).symm

theorem coprimeQ_mul_right {t c : Int} {a b d : QInt t c}
    (h1 : IsCoprimeQ a b) (h2 : IsCoprimeQ a d) : IsCoprimeQ a (b * d) := by
  rcases h1 with ⟨u1, v1, e1⟩
  rcases h2 with ⟨u2, v2, e2⟩
  refine ⟨u1 * (a * u2) + u1 * (v2 * d) + (v1 * b) * u2, v1 * v2, ?_⟩
  have ht1 : (u1 * (a * u2)) * a = (u1 * a) * (u2 * a) := by
    rw [mul_assoc u1 (a * u2) a, mul_assoc a u2 a, ← mul_assoc u1 a (u2 * a)]
  have ht2 : (u1 * (v2 * d)) * a = (u1 * a) * (v2 * d) := by
    rw [mul_assoc, mul_comm (v2 * d) a, ← mul_assoc]
  have ht3 : ((v1 * b) * u2) * a = (v1 * b) * (u2 * a) := mul_assoc _ _ _
  have ht4 : (v1 * v2) * (b * d) = (v1 * b) * (v2 * d) := by
    rw [mul_assoc, ← mul_assoc v2 b d, mul_comm v2 b, mul_assoc, ← mul_assoc]
  rw [right_distrib, right_distrib, ht1, ht2, ht3, ht4, add_assoc, ← left_distrib (v1 * b),
      ← left_distrib (u1 * a), ← right_distrib, e1, e2, one_mul]

theorem coprimeQ_pow_right {t c : Int} {a b : QInt t c} (h : IsCoprimeQ a b) :
    ∀ k : Nat, IsCoprimeQ a (b ^ k)
  | 0 => ⟨0, 1, by rw [pow_zero, zero_mul, one_mul, zero_add]⟩
  | k + 1 => by rw [pow_succ]; exact coprimeQ_mul_right (coprimeQ_pow_right h k) h

theorem coprimeQ_pow_both {t c : Int} {a b : QInt t c} (h : IsCoprimeQ a b) (m n : Nat) :
    IsCoprimeQ (a ^ m) (b ^ n) :=
  isCoprimeQ_symm (coprimeQ_pow_right (isCoprimeQ_symm (coprimeQ_pow_right h n)) m)

def IrreducibleQ {t c : Int} (π : QInt t c) : Prop :=
  π ≠ 0 ∧ ¬IsUnitQ π ∧ ∀ x y : QInt t c, π = x * y → IsUnitQ x ∨ IsUnitQ y

theorem irreducibleQ_dvd_or_coprime {t c : Int} (hP : IsThreeRingParam t c)
    {π a : QInt t c} (hirr : IrreducibleQ π) : DvdQ π a ∨ IsCoprimeQ π a := by
  by_cases hd : DvdQ π a
  · exact .inl hd
  · right
    rw [isCoprimeQ_iff_no_common_nonunit hP]
    intro d ⟨k, hπ⟩ hda
    rcases hirr.2.2 d k hπ with hdu | ⟨kinv, hkinv⟩
    · exact hdu
    · exfalso
      have hπd : DvdQ π d := ⟨kinv, by rw [hπ, mul_assoc, hkinv, mul_one]⟩
      exact hd (dvdQ_trans hπd hda)

theorem prime_of_irreducibleQ {t c : Int} (hP : IsThreeRingParam t c)
    {π a b : QInt t c} (hirr : IrreducibleQ π) (hd : DvdQ π (a * b)) :
    DvdQ π a ∨ DvdQ π b := by
  rcases irreducibleQ_dvd_or_coprime hP (a := a) hirr with hda | hcop
  · exact .inl hda
  · exact .inr (coprimeQ_dvd_of_dvd_mul hP hcop hd)

theorem prime_dvd_pow {t c : Int} (hP : IsThreeRingParam t c)
    {π a : QInt t c} (hirr : IrreducibleQ π) : ∀ k : Nat, DvdQ π (a ^ k) → DvdQ π a
  | 0, hd => by
    exfalso; apply hirr.2.1; rcases hd with ⟨w, hw⟩; exact ⟨w, hw.symm⟩
  | k + 1, hd => by
    rw [pow_succ] at hd
    rcases prime_of_irreducibleQ hP hirr hd with h1 | h2
    · exact prime_dvd_pow hP hirr k h1
    · exact h2

/-- Every non-unit nonzero element `x ∈ QInt t c` (`norm x ≥ 2`) admits an irreducible divisor. -/
theorem exists_irreducible_divisor {t c : Int} (hP : IsThreeRingParam t c) :
    ∀ x : QInt t c, 2 ≤ norm x → ∃ π : QInt t c, IrreducibleQ π ∧ DvdQ π x
  | x, hx2 => by
    have hx_nz : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hx2; omega
    have hx_nu : ¬IsUnitQ x := fun hu => by
      have := (isUnitQ_iff_norm_eq_one hP x).mp hu; omega
    by_cases hirr : ∀ a b : QInt t c, x = a * b → IsUnitQ a ∨ IsUnitQ b
    · exact ⟨x, ⟨hx_nz, hx_nu, hirr⟩, dvdQ_refl x⟩
    · have hex : ∃ a b : QInt t c, x = a * b ∧ ¬IsUnitQ a ∧ ¬IsUnitQ b := by
        by_contra hno
        apply hirr
        intro a b hab
        by_contra hne
        exact hno ⟨a, b, hab, fun h1 => hne (.inl h1), fun h2 => hne (.inr h2)⟩
      rcases hex with ⟨a, b, hab, ha_nu, hb_nu⟩
      have ha_nz : a ≠ 0 := fun h0 => hx_nz (by rw [hab, h0, zero_mul])
      have hb_nz : b ≠ 0 := fun h0 => hx_nz (by rw [hab, h0, mul_zero])
      have hna2 : 2 ≤ norm a := norm_ge_two_of_nonunit hP ha_nz ha_nu
      have hnb2 : 2 ≤ norm b := norm_ge_two_of_nonunit hP hb_nz hb_nu
      have hnx_eq : norm x = norm a * norm b := by rw [hab, norm_mul]
      have hna_lt : (norm a).toNat < (norm x).toNat := by
        have := Int.mul_le_mul_of_nonneg_left hnb2 (by omega : 0 ≤ norm a)
        omega
      obtain ⟨π, hπ_irr, hπa⟩ := exists_irreducible_divisor hP a hna2
      exact ⟨π, hπ_irr, dvdQ_trans hπa ⟨b, hab⟩⟩
termination_by x => (norm x).toNat

/-- **UFD Coprime Power Splitting** in `QInt t c`: if `IsCoprimeQ A B` and `A * B = u * (C ^ m)`
    with `u ∈ {1, -1}` and `m ≥ 1`, then `A = u₁ * (a₁ ^ m)` and `B = u₂ * (b₁ ^ m)` for units `u₁, u₂`. -/
theorem coprimeQ_mul_eq_unit_mul_pow {t c : Int} (hP : IsThreeRingParam t c) {m : Nat} (hm : 1 ≤ m) :
    ∀ {A B C u : QInt t c}, IsCoprimeQ A B → IsUnitQ u → C ≠ 0 → A * B = u * (C ^ m) →
      ∃ u1 a1 u2 b1 : QInt t c, IsUnitQ u1 ∧ IsUnitQ u2 ∧ A = u1 * (a1 ^ m) ∧ B = u2 * (b1 ^ m)
  | A, B, C, u, hcop, hu, hC_nz, heq => by
    by_cases hCu : IsUnitQ C
    · have hCm_u : IsUnitQ (C ^ m) := by
        rcases (isUnitQ_iff_pm_one hP C).mp hCu with rfl | rfl
        · rw [one_pow]; exact ⟨1, one_mul 1⟩
        · refine ⟨(-1) ^ m, ?_⟩
          rw [← mul_pow, neg_one_mul_neg_one, one_pow]
      rcases hu with ⟨uinv, huinv⟩
      rcases hCm_u with ⟨cinv, hcinv⟩
      have hAB_u : (A * B) * (cinv * uinv) = 1 := by
        rw [heq]
        have : (u * (C ^ m)) * (cinv * uinv) = u * ((C ^ m * cinv) * uinv) := by
          apply QInt.ext <;> simp <;> grind
        rw [this, hcinv, one_mul, huinv]
      have hAu : IsUnitQ A := ⟨B * (cinv * uinv), by rw [← mul_assoc, hAB_u]⟩
      have hBu : IsUnitQ B := ⟨A * (cinv * uinv), by rw [← mul_assoc, mul_comm B A, hAB_u]⟩
      exact ⟨A, 1, B, 1, hAu, hBu, by rw [one_pow, mul_one], by rw [one_pow, mul_one]⟩
    · have hnC2 : 2 ≤ norm C := norm_ge_two_of_nonunit hP hC_nz hCu
      obtain ⟨π, hπ_irr, ⟨C', hC_eq⟩⟩ := exists_irreducible_divisor hP C hnC2
      have hπ_nz : π ≠ 0 := hπ_irr.1
      have hC'_nz : C' ≠ 0 := fun h0 => hC_nz (by rw [hC_eq, h0, mul_zero])
      have hnπ2 : 2 ≤ norm π := norm_ge_two_of_nonunit hP hπ_nz hπ_irr.2.1
      have hnC'_pos : 1 ≤ norm C' := norm_pos hP hC'_nz
      have h_lt : (norm C').toNat < (norm C).toNat := by
        have hnm : norm C = norm π * norm C' := by rw [hC_eq, norm_mul]
        have := Int.mul_le_mul_of_nonneg_right hnπ2 (by omega : 0 ≤ norm C')
        omega
      have hπ_AB : DvdQ π (A * B) := by
        rw [heq, hC_eq, mul_pow]
        obtain ⟨m1, rfl⟩ : ∃ m1, m = m1 + 1 := ⟨m - 1, by omega⟩
        rw [pow_succ π m1]
        exact ⟨u * ((π ^ m1) * (C' ^ (m1 + 1))), by apply QInt.ext <;> simp <;> grind⟩
      rcases prime_of_irreducibleQ hP hπ_irr hπ_AB with hπA | hπB
      · have hnot_πB : ¬DvdQ π B := fun hB =>
          hπ_irr.2.1 ((isCoprimeQ_iff_no_common_nonunit hP A B).mp hcop π hπA hB)
        have hcop_πB : IsCoprimeQ π B := by
          rcases irreducibleQ_dvd_or_coprime hP (a := B) hπ_irr with hbad | hc
          · exact absurd hbad hnot_πB
          · exact hc
        have hcop_πmB : IsCoprimeQ (π ^ m) B := isCoprimeQ_symm (coprimeQ_pow_right (isCoprimeQ_symm hcop_πB) m)
        have hπm_AB : DvdQ (π ^ m) (B * A) := by
          rw [mul_comm, heq, hC_eq, mul_pow]
          exact ⟨u * (C' ^ m), by apply QInt.ext <;> simp <;> grind⟩
        obtain ⟨A', hA_eq⟩ := coprimeQ_dvd_of_dvd_mul hP hcop_πmB hπm_AB
        have hcancel : (π ^ m) * (A' * B) = (π ^ m) * (u * (C' ^ m)) := by
          have h1 : (π ^ m) * (A' * B) = ((π ^ m) * A') * B := (mul_assoc _ _ _).symm
          rw [h1, ← hA_eq, heq, hC_eq, mul_pow]
          apply QInt.ext <;> simp <;> grind
        have heq' : A' * B = u * (C' ^ m) := mul_left_cancel hP (pow_ne_zero hP hπ_nz m) hcancel
        have hcop' : IsCoprimeQ A' B := by
          rw [isCoprimeQ_iff_no_common_nonunit hP]
          intro d hdA' hdB
          exact (isCoprimeQ_iff_no_common_nonunit hP A B).mp hcop d
            (by rw [hA_eq]; exact dvdQ_mul_left (π ^ m) hdA') hdB
        obtain ⟨u1, a1, u2, b1, hu1, hu2, hA'_pow, hB_pow⟩ :=
          coprimeQ_mul_eq_unit_mul_pow hP hm hcop' hu hC'_nz heq'
        refine ⟨u1, π * a1, u2, b1, hu1, hu2, ?_, hB_pow⟩
        rw [hA_eq, hA'_pow, mul_pow]; apply QInt.ext <;> simp <;> grind
      · have hnot_πA : ¬DvdQ π A := fun hA =>
          hπ_irr.2.1 ((isCoprimeQ_iff_no_common_nonunit hP A B).mp hcop π hA hπB)
        have hcop_πA : IsCoprimeQ π A := by
          rcases irreducibleQ_dvd_or_coprime hP (a := A) hπ_irr with hbad | hc
          · exact absurd hbad hnot_πA
          · exact hc
        have hcop_πmA : IsCoprimeQ (π ^ m) A := isCoprimeQ_symm (coprimeQ_pow_right (isCoprimeQ_symm hcop_πA) m)
        have hπm_AB : DvdQ (π ^ m) (A * B) := by
          rw [heq, hC_eq, mul_pow]
          exact ⟨u * (C' ^ m), by apply QInt.ext <;> simp <;> grind⟩
        obtain ⟨B', hB_eq⟩ := coprimeQ_dvd_of_dvd_mul hP hcop_πmA hπm_AB
        have hcancel : (π ^ m) * (A * B') = (π ^ m) * (u * (C' ^ m)) := by
          have h1 : (π ^ m) * (A * B') = A * ((π ^ m) * B') := by
            apply QInt.ext <;> simp <;> grind
          rw [h1, ← hB_eq, heq, hC_eq, mul_pow]
          apply QInt.ext <;> simp <;> grind
        have heq' : A * B' = u * (C' ^ m) := mul_left_cancel hP (pow_ne_zero hP hπ_nz m) hcancel
        have hcop' : IsCoprimeQ A B' := by
          rw [isCoprimeQ_iff_no_common_nonunit hP]
          intro d hdA hdB'
          exact (isCoprimeQ_iff_no_common_nonunit hP A B).mp hcop d hdA
            (by rw [hB_eq]; exact dvdQ_mul_left (π ^ m) hdB')
        obtain ⟨u1, a1, u2, b1, hu1, hu2, hA_pow, hB'_pow⟩ :=
          coprimeQ_mul_eq_unit_mul_pow hP hm hcop' hu hC'_nz heq'
        refine ⟨u1, a1, u2, π * b1, hu1, hu2, hA_pow, ?_⟩
        rw [hB_eq, hB'_pow, mul_pow]; apply QInt.ext <;> simp <;> grind
termination_by _ _ C _ => (norm C).toNat

/-- When `m = 2 * r + 1` is odd, units `{±1}` absorb directly into `m`-th powers! -/
theorem coprimeQ_mul_eq_odd_pow {t c : Int} (hP : IsThreeRingParam t c)
    {m : Nat} (hm : 1 ≤ m) (hodd : m % 2 = 1)
    {A B C : QInt t c} (hcop : IsCoprimeQ A B) (hC_nz : C ≠ 0) (heq : A * B = C ^ m) :
    ∃ γ1 γ2 : QInt t c, A = γ1 ^ m ∧ B = γ2 ^ m := by
  obtain ⟨u1, a1, u2, b1, hu1, hu2, hA, hB⟩ :=
    coprimeQ_mul_eq_unit_mul_pow hP hm hcop ⟨1, one_mul 1⟩ hC_nz (by rw [one_mul]; exact heq)
  obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
  have habsorb : ∀ u a : QInt t c, IsUnitQ u → ∃ γ : QInt t c, u * (a ^ (2 * r + 1)) = γ ^ (2 * r + 1) := by
    intro u a hu
    rcases (isUnitQ_iff_pm_one hP u).mp hu with rfl | rfl
    · exact ⟨a, one_mul _⟩
    · refine ⟨-a, ?_⟩
      rw [neg_pow_odd]
      apply QInt.ext <;> simp <;> omega
  obtain ⟨γ1, hγ1⟩ := habsorb u1 a1 hu1
  obtain ⟨γ2, hγ2⟩ := habsorb u2 b1 hu2
  exact ⟨γ1, γ2, hA.trans hγ1, hB.trans hγ2⟩

/-- Odd-exponent power injectivity in `QInt t c`: for any odd `k`, `x^k = y^k → x = y`. -/
theorem pow_inj_oddQ {t c : Int} (hP : IsThreeRingParam t c)
    {k : Nat} (hk_odd : k % 2 = 1) : ∀ {x y : QInt t c}, x ^ k = y ^ k → x = y
  | x, y, hxy => by
    obtain ⟨r, hkr⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
    by_cases hx0 : x = 0
    · subst hx0
      by_contra hy_ne
      have h0k : (0 : QInt t c) ^ k = 0 := by rw [hkr, pow_succ, mul_zero]
      rw [h0k] at hxy
      exact pow_ne_zero hP (Ne.symm hy_ne) k hxy.symm
    · have hy0 : y ≠ 0 := by
        intro h0; subst h0
        have h0k : (0 : QInt t c) ^ k = 0 := by rw [hkr, pow_succ, mul_zero]
        rw [h0k] at hxy
        exact pow_ne_zero hP hx0 k hxy
      by_cases hcop : IsCoprimeQ x y
      · have hcop_k : IsCoprimeQ (x ^ k) (y ^ k) := coprimeQ_pow_both hcop k k
        have hxu_k : IsUnitQ (x ^ k) :=
          (isCoprimeQ_iff_no_common_nonunit hP (x ^ k) (y ^ k)).mp hcop_k (x ^ k)
            (dvdQ_refl _) ⟨1, by rw [← hxy, mul_one]⟩
        have hnx_k : (norm x) ^ k = 1 := by
          rw [← norm_pow]; exact (isUnitQ_iff_norm_eq_one hP (x ^ k)).mp hxu_k
        have hnx1 : norm x = 1 := by
          by_contra hne1
          have hx2 : 2 ≤ norm x :=
            norm_ge_two_of_nonunit hP hx0 (fun h => hne1 ((isUnitQ_iff_norm_eq_one hP x).mp h))
          have h1 : (2 : Int) ^ k ≤ (norm x) ^ k := int_pow_ge_of_ge (by decide) hx2 k
          rw [hkr] at hnx_k
          rw [hkr, Int.pow_succ] at h1
          have hm1 : 1 ≤ (2 : Int) ^ (2 * r) := int_pow_ge_one (by decide) (2 * r)
          omega
        have hny1 : norm y = 1 := by
          have hny_k : (norm y) ^ k = 1 := by
            rw [← norm_pow, ← hxy, norm_pow, hnx1, int_one_pow]
          by_contra hne1
          have hy2 : 2 ≤ norm y :=
            norm_ge_two_of_nonunit hP hy0 (fun h => hne1 ((isUnitQ_iff_norm_eq_one hP y).mp h))
          have h1 : (2 : Int) ^ k ≤ (norm y) ^ k := int_pow_ge_of_ge (by decide) hy2 k
          rw [hkr] at hny_k
          rw [hkr, Int.pow_succ] at h1
          have hm1 : 1 ≤ (2 : Int) ^ (2 * r) := int_pow_ge_one (by decide) (2 * r)
          omega
        rcases (norm_eq_one_iff_pm_one hP x).mp hnx1 with rfl | rfl <;>
          rcases (norm_eq_one_iff_pm_one hP y).mp hny1 with rfl | rfl
        · rfl
        · exfalso
          rw [hkr, one_pow, neg_pow_odd 1 r, one_pow] at hxy
          have := congrArg QInt.re hxy; simp at this
        · exfalso
          rw [hkr, one_pow, neg_pow_odd 1 r, one_pow] at hxy
          have := congrArg QInt.re hxy; simp at this
        · rfl
      · rw [isCoprimeQ_iff_no_common_nonunit hP] at hcop
        have hex : ∃ d : QInt t c, DvdQ d x ∧ DvdQ d y ∧ ¬IsUnitQ d := by
          by_contra hall; apply hcop; intro d hdx hdy; by_contra hdnu; exact hall ⟨d, hdx, hdy, hdnu⟩
        rcases hex with ⟨d, hdx, hdy, hdnu⟩
        have hd0 : d ≠ 0 := fun h0 => hx0 (by rcases hdx with ⟨q, hq⟩; rw [hq, h0, zero_mul])
        obtain ⟨π, hπ, hπd⟩ := exists_irreducible_divisor hP d (norm_ge_two_of_nonunit hP hd0 hdnu)
        obtain ⟨x', rfl⟩ := dvdQ_trans hπd hdx
        obtain ⟨y', rfl⟩ := dvdQ_trans hπd hdy
        have hπk_nz : π ^ k ≠ 0 := pow_ne_zero hP hπ.1 k
        have hxy' : x' ^ k = y' ^ k := by
          apply mul_left_cancel hP hπk_nz
          rw [← mul_pow, ← mul_pow, hxy]
        have hx'0 : x' ≠ 0 := fun h0 => hx0 (by rw [h0, mul_zero])
        have hnπ : 2 ≤ norm π := norm_ge_two_of_nonunit hP hπ.1 hπ.2.1
        have hnx'_pos : 1 ≤ norm x' := norm_pos hP hx'0
        have h_lt : (norm x').toNat < (norm (π * x')).toNat := by
          rw [norm_mul]
          have := Int.mul_le_mul_of_nonneg_right hnπ (by omega : 0 ≤ norm x')
          omega
        rw [pow_inj_oddQ hP hk_odd hxy']
termination_by x _ => (norm x).toNat

/-- Prime divisibility in `Nat`: `p ∣ a * b → p ∣ a ∨ p ∣ b`. -/
theorem nat_prime_dvd_mul {p a b : Nat} (hp : IsNatPrime p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact .inl hpa
  · right
    have hcop : Nat.Coprime p a := by
      unfold Nat.Coprime
      have hgp_dvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      have hgp_dvd_a : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
      rcases hp.2 (Nat.gcd p a) hgp_dvd_p with h1 | hpeq
      · exact h1
      · exfalso; rw [← hpeq] at hpa; exact hpa hgp_dvd_a
    exact nat_coprime_dvd_of_dvd_mul hcop hd

/-- Coprime `k`-th power splitting in `Nat`: if `gcd(a, b) = 1` and `a * b = m ^ k` (`k ≥ 1`),
    then `a = a1 ^ k` and `b = b1 ^ k`. -/
theorem nat_coprime_mul_eq_pow {a b m k : Nat} (hk : 1 ≤ k)
    (hcop : Nat.Coprime a b) (heq : a * b = m ^ k) :
    ∃ a1 b1 : Nat, a = a1 ^ k ∧ b = b1 ^ k := by
  have wf : ∀ n : Nat, ∀ a b : Nat, Nat.Coprime a b → a * b = n ^ k →
      ∃ a1 b1 : Nat, a = a1 ^ k ∧ b = b1 ^ k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hcop heq
      by_cases hn0 : n = 0
      · subst hn0
        have h0k : 0 ^ k = 0 := Nat.zero_pow (by omega)
        rw [h0k] at heq
        rcases Nat.mul_eq_zero.mp heq with rfl | rfl
        · have hb1 : b = 1 := by simpa [Nat.Coprime] using hcop
          subst hb1
          exact ⟨0, 1, h0k.symm, (Nat.one_pow k).symm⟩
        · have ha1 : a = 1 := by simpa [Nat.Coprime] using hcop
          subst ha1
          exact ⟨1, 0, (Nat.one_pow k).symm, h0k.symm⟩
      · by_cases hn1 : n = 1
        · subst hn1
          rw [Nat.one_pow] at heq
          have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_right heq
          have hb1 : b = 1 := Nat.eq_one_of_mul_eq_one_left heq
          subst ha1; subst hb1
          exact ⟨1, 1, (Nat.one_pow k).symm, (Nat.one_pow k).symm⟩
        · have hn2 : 2 ≤ n := by omega
          obtain ⟨p, hp, c', rfl⟩ := exists_prime_factor n hn2
          have hp2 : 2 ≤ p := hp.1
          have hc'pos : 0 < c' := by
            by_contra h0
            have hz : c' = 0 := by omega
            rw [hz, Nat.mul_zero] at hn2
            omega
          have hc'_lt : c' < p * c' := by
            have : 1 * c' < p * c' := Nat.mul_lt_mul_of_pos_right (by omega) hc'pos
            omega
          have hpk_dvd : p ^ k ∣ a * b := ⟨c' ^ k, by rw [heq, Nat.mul_pow]⟩
          have hp_dvd : p ∣ a * b := by
            have : p ∣ p ^ k := ⟨p ^ (k - 1), by
              cases k with
              | zero => omega
              | succ r => simp [Nat.pow_succ, Nat.mul_comm]⟩
            exact Nat.dvd_trans this hpk_dvd
          have hpk_pos : 0 < p ^ k := Nat.pow_pos (by omega)
          rcases nat_prime_dvd_mul hp hp_dvd with hpa | hpb
          · have hcop_pb : Nat.Coprime p b := by
              unfold Nat.Coprime
              have hg_p : Nat.gcd p b ∣ p := Nat.gcd_dvd_left p b
              have hg_b : Nat.gcd p b ∣ b := Nat.gcd_dvd_right p b
              rcases hp.2 _ hg_p with h1 | hpeq
              · exact h1
              · exfalso
                have hga : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa (by rwa [← hpeq])
                rw [hcop] at hga; have := Nat.le_of_dvd (by decide) hga; omega
            have hcop_pkb : Nat.Coprime (p ^ k) b := Nat.Coprime.pow_left k hcop_pb
            obtain ⟨a', rfl⟩ := nat_coprime_dvd_of_dvd_mul hcop_pkb (by rw [Nat.mul_comm]; exact hpk_dvd)
            have heq' : a' * b = c' ^ k := by
              apply Nat.eq_of_mul_eq_mul_left hpk_pos
              calc
                p ^ k * (a' * b) = (p ^ k * a') * b := (Nat.mul_assoc _ _ _).symm
                _ = (p * c') ^ k := heq
                _ = p ^ k * c' ^ k := Nat.mul_pow p c' k
            have hcop' : Nat.Coprime a' b :=
              Nat.Coprime.coprime_dvd_left (⟨p ^ k, Nat.mul_comm _ _⟩ : a' ∣ p ^ k * a') hcop
            obtain ⟨a1, b1, rfl, rfl⟩ := ih c' hc'_lt a' b hcop' heq'
            exact ⟨p * a1, b1, (Nat.mul_pow p a1 k).symm, rfl⟩
          · have hcop_pa : Nat.Coprime p a := by
              unfold Nat.Coprime
              have hg_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
              have hg_a : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
              rcases hp.2 _ hg_p with h1 | hpeq
              · exact h1
              · exfalso
                have hgb : p ∣ Nat.gcd a b := Nat.dvd_gcd (by rwa [← hpeq]) hpb
                rw [hcop] at hgb; have := Nat.le_of_dvd (by decide) hgb; omega
            have hcop_pka : Nat.Coprime (p ^ k) a := Nat.Coprime.pow_left k hcop_pa
            obtain ⟨b', rfl⟩ := nat_coprime_dvd_of_dvd_mul hcop_pka hpk_dvd
            have heq' : a * b' = c' ^ k := by
              apply Nat.eq_of_mul_eq_mul_left hpk_pos
              calc
                p ^ k * (a * b') = a * (p ^ k * b') := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (p ^ k) a, Nat.mul_assoc]
                _ = (p * c') ^ k := heq
                _ = p ^ k * c' ^ k := Nat.mul_pow p c' k
            have hcop' : Nat.Coprime a b' :=
              Nat.Coprime.coprime_dvd_right (⟨p ^ k, Nat.mul_comm _ _⟩ : b' ∣ p ^ k * b') hcop
            obtain ⟨a1, b1, rfl, rfl⟩ := ih c' hc'_lt a b' hcop' heq'
            exact ⟨a1, p * b1, rfl, (Nat.mul_pow p b1 k).symm⟩
  exact wf m a b hcop heq

end EuclideanCatalan
