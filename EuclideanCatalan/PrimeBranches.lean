module

public import EuclideanCatalan.UnitsEvenEqualOdd

@[expose] public section

/-!
# `EuclideanCatalan/PrimeBranches.lean`

Unconditional proofs of Theorems 1.7 and 1.8 across all three norm-Euclidean imaginary
quadratic rings `ℤ[√-2]`, `ℤ[(1 + √-7)/2]`, and `ℤ[(1 + √-11)/2]`:
- `thm7_odd_prime_diff_two_all_three`: Characterization of `γ₂^p - γ₁^p = 2` across all three rings;
- `thm8_no_mixed_3_p_coprime_three`: Mixed `{3, p}` impossibility `ε α³ + δ β^p ≠ 1` when `gcd(β, 3) = 1`.
-/

namespace EuclideanCatalan

open QInt

/-! ### Section 1: Norm-Gap Bound `(n2^p - n1^p)² > 8 * (n2^p + n1^p)` (`p ≥ 5`) -/

theorem pow_diff_ge_five_base {n1 n2 : Int} (hn1 : 1 ≤ n1) (hlt : n1 < n2) :
    ∀ p : Nat, 5 ≤ p → 5 * (n1 ^ (p - 1)) + 26 ≤ n2 ^ p - n1 ^ p
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by
    change 5 * (n1 ^ (4 : Nat)) + 26 ≤ n2 ^ (5 : Nat) - n1 ^ (5 : Nat)
    have hle : n1 + 1 ≤ n2 := by omega
    have hp5 : (n1 + 1) ^ (5 : Nat) ≤ n2 ^ (5 : Nat) := int_pow_ge_of_ge (by omega) hle 5
    have hexp : (n1 + 1) ^ (5 : Nat) - n1 ^ (5 : Nat) - (5 * (n1 ^ (4 : Nat)) + 26) =
        10 * (n1 ^ (3 : Nat)) + 10 * (n1 ^ (2 : Nat)) + 5 * n1 - 25 := by
      simp [Int.pow_succ]; grind
    have h3 : 1 ≤ n1 ^ (3 : Nat) := int_pow_ge_one hn1 3
    have h2 : 1 ≤ n1 ^ (2 : Nat) := int_pow_ge_one hn1 2
    omega
  | k + 6, _ => by
    have ih := pow_diff_ge_five_base hn1 hlt (k + 5) (by omega)
    have hsub_ih : (k + 5) - 1 = k + 4 := by omega
    rw [hsub_ih] at ih
    have hdecomp : n2 ^ (k + 6) - n1 ^ (k + 6) =
        n2 * (n2 ^ (k + 5) - n1 ^ (k + 5)) + (n2 - n1) * (n1 ^ (k + 5)) := by
      rw [Int.pow_succ n2 (k + 5), Int.pow_succ n1 (k + 5)]; grind
    have hle : n1 + 1 ≤ n2 := by omega
    have h1 : 1 ≤ n1 ^ (k + 4) := int_pow_ge_one hn1 (k + 4)
    have h2 : 1 ≤ n1 ^ (k + 5) := int_pow_ge_one hn1 (k + 5)
    have hmul : (n1 + 1) * (5 * (n1 ^ (k + 4)) + 26) ≤ n2 * (n2 ^ (k + 5) - n1 ^ (k + 5)) :=
      Int.mul_le_mul hle ih (by omega) (by omega)
    have hexp : (n1 + 1) * (5 * (n1 ^ (k + 4)) + 26) =
        5 * (n1 ^ (k + 5)) + 5 * (n1 ^ (k + 4)) + 26 * n1 + 26 := by
      rw [Int.pow_succ n1 (k + 4)]; grind
    have hrem_nn : 0 ≤ (n2 - n1) * (n1 ^ (k + 5)) := Int.mul_nonneg (by omega) (by omega)
    have hsub_idx : (k + 6) - 1 = k + 5 := by omega
    rw [hsub_idx, hdecomp]; omega

theorem pow_gap_gt_eight_sum {n1 n2 : Int} {p : Nat}
    (hn1 : 1 ≤ n1) (hlt : n1 < n2) (hp : 5 ≤ p) :
    8 * (n2 ^ p + n1 ^ p) < (n2 ^ p - n1 ^ p) * (n2 ^ p - n1 ^ p) := by
  let D := n2 ^ p - n1 ^ p
  let M := n1 ^ (p - 1)
  change 8 * (n2 ^ p + n1 ^ p) < D * D
  have hD_ge : 5 * M + 26 ≤ D := pow_diff_ge_five_base hn1 hlt p hp
  have hM_ge1 : 1 ≤ M := int_pow_ge_one hn1 (p - 1)
  have h2p : M * M = (n1 ^ p) * (n1 ^ (p - 2)) := by
    dsimp [M]; rw [← int_pow_add, ← int_pow_add]
    have hexp : (p - 1) + (p - 1) = p + (p - 2) := by omega
    rw [hexp]
  have hp2_ge1 : 1 ≤ n1 ^ (p - 2) := int_pow_ge_one hn1 (p - 2)
  have hnp_ge1 : 1 ≤ n1 ^ p := int_pow_ge_one hn1 p
  have hMM_ge : n1 ^ p ≤ M * M := by
    rw [h2p]
    have hmul1 := Int.mul_le_mul_of_nonneg_left hp2_ge1 (by omega : 0 ≤ n1 ^ p)
    rw [Int.mul_one] at hmul1; exact hmul1
  have hD_prod : (5 * M + 26) * (5 * M + 18) ≤ D * (D - 8) :=
    Int.mul_le_mul hD_ge (by omega) (by omega) (by omega)
  have hexp_prod : (5 * M + 26) * (5 * M + 18) = 25 * (M * M) + 220 * M + 468 := by grind
  have hident : D * D - 8 * (n2 ^ p + n1 ^ p) = D * (D - 8) - 16 * (n1 ^ p) := by
    dsimp [D]; grind
  omega

theorem prime_ge_five_odd {p : Nat} (hp : IsNatPrime p) (h5 : 5 ≤ p) : p % 2 = 1 := by
  by_contra heven
  have h2 : 2 ∣ p := ⟨p / 2, by omega⟩
  rcases hp.2 2 h2 with h | h <;> omega

theorem norm_add_two_diff_sq_id {t c : Int} (y : QInt t c) :
    8 * (norm (y + ofInt 2) + norm y) - 16 -
      (norm (y + ofInt 2) - norm y) * (norm (y + ofInt 2) - norm y) =
    4 * ((4 * c - t * t) * (y.im * y.im)) := by
  unfold norm; simp; grind

theorem norm_add_two_sub_norm {t c : Int} (y : QInt t c) :
    norm (y + ofInt 2) - norm y = 2 * trace y + 4 := by
  unfold norm trace; simp; grind

/-! ### Section 2: Equal-Prime Difference Two `γ₂^p - γ₁^p = 2` (Theorem 1.7) -/

theorem lucasP_one_three_mod4 :
    ∀ q : Nat,
      lucasP 1 3 (6 * q) % 4 = 2 ∧
      lucasP 1 3 (6 * q + 1) % 4 = 1 ∧
      lucasP 1 3 (6 * q + 2) % 4 = 3 ∧
      lucasP 1 3 (6 * q + 3) % 4 = 0 ∧
      lucasP 1 3 (6 * q + 4) % 4 = 3 ∧
      lucasP 1 3 (6 * q + 5) % 4 = 3
  | 0 => by decide
  | q + 1 => by
    have ⟨h0, h1, h2, h3, h4, h5⟩ := lucasP_one_three_mod4 q
    have e0 : lucasP 1 3 (6 * (q + 1)) = 1 * lucasP 1 3 (6 * q + 5) - 3 * lucasP 1 3 (6 * q + 4) := rfl
    have e1 : lucasP 1 3 (6 * (q + 1) + 1) = 1 * lucasP 1 3 (6 * (q + 1)) - 3 * lucasP 1 3 (6 * q + 5) := rfl
    have e2 : lucasP 1 3 (6 * (q + 1) + 2) = 1 * lucasP 1 3 (6 * (q + 1) + 1) - 3 * lucasP 1 3 (6 * (q + 1)) := rfl
    have e3 : lucasP 1 3 (6 * (q + 1) + 3) = 1 * lucasP 1 3 (6 * (q + 1) + 2) - 3 * lucasP 1 3 (6 * (q + 1) + 1) := rfl
    have e4 : lucasP 1 3 (6 * (q + 1) + 4) = 1 * lucasP 1 3 (6 * (q + 1) + 3) - 3 * lucasP 1 3 (6 * (q + 1) + 2) := rfl
    have e5 : lucasP 1 3 (6 * (q + 1) + 5) = 1 * lucasP 1 3 (6 * (q + 1) + 4) - 3 * lucasP 1 3 (6 * (q + 1) + 3) := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e0]; omega
    · rw [e1, e0]; omega
    · rw [e2, e1, e0]; omega
    · rw [e3, e2, e1, e0]; omega
    · rw [e4, e3, e2, e1, e0]; omega
    · rw [e5, e4, e3, e2, e1, e0]; omega

theorem lucasP_one_three_odd_ne_neg2 (K : Nat) : lucasP 1 3 (2 * K + 1) ≠ -2 := by
  intro h
  have hmod := lucasP_one_three_mod4 ((2 * K + 1) / 6)
  have hdiv : 2 * K + 1 = 6 * ((2 * K + 1) / 6) + (2 * K + 1) % 6 :=
    (Nat.div_add_mod (2 * K + 1) 6).symm
  have hrem : (2 * K + 1) % 6 = 1 ∨ (2 * K + 1) % 6 = 3 ∨ (2 * K + 1) % 6 = 5 := by omega
  rcases hrem with hr | hr | hr <;> (rw [hr] at hdiv; rw [hdiv] at h; omega)

private theorem pow2_le_lt_pow4 : ∀ k : Nat, 2 ≤ k → k < 2 ^ (2 * k - 2)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | k + 3, _ => by
    have ih := pow2_le_lt_pow4 (k + 2) (by omega)
    have hexp : 2 * (k + 3) - 2 = (2 * (k + 2) - 2) + 2 := by omega
    rw [hexp, Nat.pow_add 2 (2 * (k + 2) - 2) 2]
    have h4 : 2 ^ 2 = 4 := rfl
    rw [h4]; omega

private theorem int_ofNat_mul (a b : Nat) :
    Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

private theorem int_ofNat_pow (a : Nat) :
    ∀ k : Nat, Int.ofNat (a ^ k) = (Int.ofNat a) ^ k
  | 0 => rfl
  | k + 1 => by rw [Nat.pow_succ, int_ofNat_mul, Int.pow_succ, int_ofNat_pow a k]

private theorem pow_four_B_split (B : Int) :
    ∀ j : Nat, (4 * B) ^ (j + 1) = Int.ofNat (2 ^ (2 * j + 2)) * (B ^ (j + 1))
  | 0 => by
    have : (2 : Nat) ^ (2 : Nat) = 4 := rfl
    simp [Int.pow_succ, this]
  | j' + 1 => by
    have hexp : 2 * (j' + 1) + 2 = (2 * j' + 2) + 2 := by omega
    rw [Int.pow_succ _ (j' + 1), pow_four_B_split B j', hexp,
        Nat.pow_add 2 (2 * j' + 2) 2, Int.pow_succ _ (j' + 1)]
    have h22 : Int.ofNat ((2 ^ (2 * j' + 2)) * (2 ^ (2 : Nat))) =
        Int.ofNat (2 ^ (2 * j' + 2)) * 4 := by rw [int_ofNat_mul]; rfl
    rw [h22]; grind

/-- Universal 2-adic elimination of `∑_{j=1}^K binom(2K+1, 2j) * (4B)^j = 0` for `B ≠ 0` (`K ≥ 2`). -/
theorem even_binom_sum_four_mul_ne_zero {K : Nat} {B : Int}
    (hK2 : 2 ≤ K) (hB : B ≠ 0) :
    sumInt K (fun j => Int.ofNat (binom (2 * K + 1) (2 * (j + 1))) * ((4 * B) ^ (j + 1))) ≠ 0 := by
  intro hzero
  obtain ⟨K1, rfl⟩ : ∃ K1, K = K1 + 1 := ⟨K - 1, by omega⟩
  rw [sumInt_shift_one K1] at hzero
  let A := 4 * B
  have hA_nz : A ≠ 0 := by dsimp [A]; omega
  have hb2_pos : 1 ≤ binom (2 * (K1 + 1) + 1) 2 := by
    have hsb := succ_mul_binom (2 * K1 + 2) 1
    rw [binom_one_right] at hsb
    have hi : 2 * K1 + 2 + 1 = 2 * (K1 + 1) + 1 := by omega
    have h2eq : (1 + 1 : Nat) = 2 := rfl
    rw [hi, h2eq] at hsb
    have := Nat.mul_le_mul (by omega : 2 ≤ 2 * (K1 + 1) + 1) (by omega : 1 ≤ 2 * K1 + 2)
    omega
  obtain ⟨w, q0, hbw_eq, hq0_odd⟩ := extract_pow2_nat (binom (2 * (K1 + 1) + 1) 2) hb2_pos
  have h_rem_dvd : (((2 : Int) ^ (w + 1)) * A) ∣
      sumInt K1 (fun j => Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * (j + 2))) * (A ^ (j + 2))) := by
    apply int_dvd_sumInt
    intro j _
    let k := j + 2
    have hk_ge2 : 2 ≤ k := by omega
    have hnat_dvd : (2 ^ (w + 1)) ∣ (binom (2 * (K1 + 1) + 1) (2 * k) * (2 ^ (2 * j + 2))) := by
      obtain ⟨e, k_odd, hk_eq, hk_odd_mod⟩ := extract_pow2_nat k (by omega)
      have he_lt : e + 1 ≤ 2 * j + 2 := by
        have h2e_le : 2 ^ e ≤ k := by rw [hk_eq]; exact Nat.le_mul_of_pos_right (2 ^ e) (by omega)
        have hk_lt := pow2_le_lt_pow4 k hk_ge2
        have h2k2 : 2 * k - 2 = 2 * j + 2 := by omega
        rw [h2k2] at hk_lt
        have h2e_lt : 2 ^ e < 2 ^ (2 * j + 2) := Nat.lt_of_le_of_lt h2e_le hk_lt
        by_contra hge
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 * j + 2 ≤ e)
        omega
      have hid := binom_even_pair_identity (p := 2 * (K1 + 1) + 1) (k := k) (by omega) (by omega)
      rw [hbw_eq] at hid
      obtain ⟨rem2, hrem2⟩ : ∃ rem2, 2 * j + 2 = e + (rem2 + 1) :=
        ⟨(2 * j + 2) - (e + 1), by omega⟩
      have hmul_id : (2 ^ e) * ((k_odd * (2 * k - 1)) * (binom (2 * (K1 + 1) + 1) (2 * k) * (2 ^ (2 * j + 2)))) =
          (2 ^ e) * ((2 ^ (w + 1)) * (q0 * binom (2 * (K1 + 1) + 1 - 2) (2 * k - 2) * (2 ^ rem2))) := by
        have h1 : (2 ^ e) * ((k_odd * (2 * k - 1)) * (binom (2 * (K1 + 1) + 1) (2 * k) * (2 ^ (2 * j + 2)))) =
            (k * (2 * k - 1) * binom (2 * (K1 + 1) + 1) (2 * k)) * (2 ^ (2 * j + 2)) := by
          rw [hk_eq]; grind
        rw [h1, hid, hrem2, Nat.pow_add 2 e (rem2 + 1), Nat.pow_succ 2 rem2, Nat.pow_succ 2 w]
        grind
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := e) (by decide : 0 < 2)) hmul_id
      have hd_prod : (2 ^ (w + 1)) ∣ (k_odd * (2 * k - 1)) * (binom (2 * (K1 + 1) + 1) (2 * k) * (2 ^ (2 * j + 2))) :=
        ⟨q0 * binom (2 * (K1 + 1) + 1 - 2) (2 * k - 2) * (2 ^ rem2), hcancel⟩
      have hodd_prod : (k_odd * (2 * k - 1)) % 2 = 1 := by
        have h2k1 : (2 * k - 1) % 2 = 1 := by omega
        rw [Nat.mul_mod, hk_odd_mod, h2k1]
      have hcop2 : Nat.Coprime 2 (k_odd * (2 * k - 1)) := by
        unfold Nat.Coprime
        have hg2 := Nat.gcd_dvd_left 2 (k_odd * (2 * k - 1))
        have hgk := Nat.gcd_dvd_right 2 (k_odd * (2 * k - 1))
        have hle := Nat.le_of_dvd (by decide) hg2
        have hpos := Nat.gcd_pos_of_pos_left (k_odd * (2 * k - 1)) (by decide : 0 < 2)
        by_cases heq2 : Nat.gcd 2 (k_odd * (2 * k - 1)) = 2
        · rw [heq2] at hgk; rcases hgk with ⟨c, hc⟩; omega
        · omega
      exact nat_coprime_dvd_of_dvd_mul (Nat.Coprime.pow_left (w + 1) hcop2) hd_prod
    rcases hnat_dvd with ⟨Q_nat, hQ_nat⟩
    have hAsplit : A ^ (j + 2) = A * (Int.ofNat (2 ^ (2 * j + 2)) * (B ^ (j + 1))) := by
      rw [Int.pow_succ A (j + 1), Int.mul_comm _ A]
      exact congrArg (fun z => A * z) (pow_four_B_split B j)
    rw [hAsplit]
    have hmul_cast : Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * (j + 2))) * Int.ofNat (2 ^ (2 * j + 2)) =
        Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * k) * (2 ^ (2 * j + 2))) := rfl
    have hcast : Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * (j + 2))) *
        (A * (Int.ofNat (2 ^ (2 * j + 2)) * (B ^ (j + 1)))) =
        A * (Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * k) * (2 ^ (2 * j + 2))) * (B ^ (j + 1))) := by
      rw [← hmul_cast]; grind
    rw [hcast, hQ_nat]
    have hpow_cast : Int.ofNat ((2 ^ (w + 1)) * Q_nat) = ((2 : Int) ^ (w + 1)) * Int.ofNat Q_nat := by
      rw [int_ofNat_mul, int_ofNat_pow]; rfl
    rw [hpow_cast]
    exact ⟨Int.ofNat Q_nat * (B ^ (j + 1)), by grind⟩
  rcases h_rem_dvd with ⟨R, hR⟩
  change Int.ofNat (binom (2 * (K1 + 1) + 1) 2) * (A ^ (1 : Nat)) +
      sumInt K1 (fun j => Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * (j + 2))) * (A ^ (j + 2))) = 0 at hzero
  have hA1 : A ^ (1 : Nat) = A := by simp [Int.pow_succ]
  rw [hA1, hR, hbw_eq] at hzero
  have hfac : (A * ((2 : Int) ^ w)) * (Int.ofNat q0 + 2 * R) = 0 := by
    rw [int_ofNat_mul, int_ofNat_pow, Int.pow_succ] at hzero
    grind
  rcases Int.mul_eq_zero.mp hfac with hbad | hq_ev
  · rcases Int.mul_eq_zero.mp hbad with ha0 | h2w0
    · exact hA_nz ha0
    · have := int_pow_pos (by decide : (0 : Int) < 2) w; omega
  · change (q0 : Int) + 2 * R = 0 at hq_ev; omega

/-- Paired binomial trace expansion `(1 + z)^(2K+1) + (1 - z)^(2K+1)` when `z² = ofInt A`. -/
theorem paired_binomial_even_sum {t c : Int} (z : QInt t c) (A : Int)
    (hz2 : z ^ (2 : Nat) = ofInt A) (K : Nat) :
    ((1 + z) ^ (2 * K + 1) + (1 + (-z)) ^ (2 * K + 1)).re =
      2 + 2 * sumInt K (fun j => Int.ofNat (binom (2 * K + 1) (2 * (j + 1))) * (A ^ (j + 1))) := by
  have hz_even : ∀ k : Nat, z ^ (2 * k) + (-z) ^ (2 * k) = ofInt (2 * (A ^ k)) := by
    intro k
    rw [neg_pow_even z k, pow_mul z 2 k, hz2, ← ofInt_pow]
    apply QInt.ext <;> simp <;> omega
  have hz_odd : ∀ k : Nat, z ^ (2 * k + 1) + (-z) ^ (2 * k + 1) = 0 := by
    intro k; rw [neg_pow_odd z k, add_neg_cancel]
  have hb1 := qint_binomial 1 z (2 * K + 1)
  have hb2 := qint_binomial 1 (-z) (2 * K + 1)
  have hcomb : (1 + z) ^ (2 * K + 1) + (1 + (-z)) ^ (2 * K + 1) =
      sumQ ((2 * K + 1) + 1) (fun j =>
        ofInt (Int.ofNat (binom (2 * K + 1) j)) * (z ^ j + (-z) ^ j)) := by
    rw [hb1, hb2, ← sumQ_add]
    apply sumQ_congr
    intro j _
    rw [one_pow, mul_one, left_distrib]
  have hpair : ∀ r : Nat,
      (sumQ (2 * r) (fun j =>
        ofInt (Int.ofNat (binom (2 * K + 1) j)) * (z ^ j + (-z) ^ j))).re =
      2 * sumInt r (fun k => Int.ofNat (binom (2 * K + 1) (2 * k)) * (A ^ k)) := by
    intro r; induction r with
    | zero => rfl
    | succ r' ih =>
      have h2r : 2 * (r' + 1) = (2 * r' + 1) + 1 := by omega
      rw [h2r, sumQ_succ, sumQ_succ, hz_odd r', mul_zero, add_zero,
          hz_even r', add_re, ih, ← ofInt_mul, ofInt_re, sumInt_succ]
      grind
  have hlen : (2 * K + 1) + 1 = 2 * (K + 1) := by omega
  rw [hcomb, hlen, hpair (K + 1), sumInt_shift_one K]
  simp; omega

/-- Specialized to `ZSqrtNeg2` at `z = 1, A = 1`: `∑_{j=1}^K binom(2K+1, 2j) = 2^(2K) - 1`. -/
theorem sum_even_binom_eq_pow2_sub_one (K : Nat) :
    sumInt K (fun j => Int.ofNat (binom (2 * K + 1) (2 * (j + 1)))) =
      (2 : Int) ^ (2 * K) - 1 := by
  have hp := paired_binomial_even_sum (t := 0) (c := 2) (1 : ZSqrtNeg2) 1
    (by rw [pow_two, one_mul]; rfl) K
  have hlhs : (((1 : ZSqrtNeg2) + 1) ^ (2 * K + 1) + ((1 : ZSqrtNeg2) + (-1)) ^ (2 * K + 1)).re =
      (2 : Int) ^ (2 * K + 1) := by
    have h11 : (1 : ZSqrtNeg2) + 1 = ofInt 2 := rfl
    have h1m1 : (1 : ZSqrtNeg2) + (-1) = 0 := by decide
    have h0pow : (0 : ZSqrtNeg2) ^ (2 * K + 1) = 0 := by rw [pow_succ, mul_zero]
    rw [h11, h1m1, h0pow, add_zero, ← ofInt_pow, ofInt_re]
  have hsum1 : sumInt K (fun j => Int.ofNat (binom (2 * K + 1) (2 * (j + 1))) * ((1 : Int) ^ (j + 1))) =
      sumInt K (fun j => Int.ofNat (binom (2 * K + 1) (2 * (j + 1)))) := by
    apply sumInt_congr
    intro j _; rw [int_one_pow, Int.mul_one]
  rw [hlhs, hsum1] at hp
  have h2pow : (2 : Int) ^ (2 * K + 1) = 2 * ((2 : Int) ^ (2 * K)) := by
    rw [Int.pow_succ]; grind
  omega

theorem prime_dvd_binom_lt {p r : Nat} (hp : IsNatPrime p) (hr1 : 1 ≤ r) (hrlt : r < p) :
    p ∣ binom p r := by
  obtain ⟨p1, rfl⟩ : ∃ p1, p = p1 + 1 := ⟨p - 1, by omega⟩
  obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + 1 := ⟨r - 1, by omega⟩
  have hsb := succ_mul_binom p1 r0
  have hcop : Nat.Coprime (p1 + 1) (r0 + 1) := by
    unfold Nat.Coprime
    rcases hp.2 (Nat.gcd (p1 + 1) (r0 + 1)) (Nat.gcd_dvd_left _ _) with h1 | hpeq
    · exact h1
    · exfalso
      have hd := Nat.gcd_dvd_right (p1 + 1) (r0 + 1)
      rw [hpeq] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
  exact nat_coprime_dvd_of_dvd_mul hcop ⟨binom p1 r0, hsb⟩

/-- Unified step reducing `γ₂^p - γ₁^p = 2` (`p = 2K+1 ≥ 5` prime) across all 3 rings to
    `γ₂ = -conj γ₁`, `trace (γ₁^p) = -2`, and `trace γ₁ = -2`. -/
theorem diff_two_reduce_to_trace_neg2 {t c : Int} (hP : IsThreeRingParam t c)
    {p : Nat} {γ1 γ2 : QInt t c}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hγ1 : γ1 ≠ 0) (hγ2 : γ2 ≠ 0)
    (heq : γ2 ^ p - γ1 ^ p = ofInt 2) :
    γ2 = -conj γ1 ∧ trace (γ1 ^ p) = -2 ∧ trace γ1 = -2 := by
  have hp_odd : p % 2 = 1 := prime_ge_five_odd hp h5
  obtain ⟨K, hK_eq⟩ : ∃ K, p = 2 * K + 1 := ⟨p / 2, by omega⟩
  let y := γ1 ^ p
  have hx_eq : γ2 ^ p = y + ofInt 2 := by
    apply QInt.ext
    · have := congrArg QInt.re heq; simp [y] at this ⊢; omega
    · have := congrArg QInt.im heq; simp [y] at this ⊢; omega
  have hD := disc_bounds_of_param hP
  have hcs_id := norm_add_two_diff_sq_id y
  have hD_nn : 0 ≤ 4 * ((4 * c - t * t) * (y.im * y.im)) := by
    have := Int.mul_nonneg (by omega : 0 ≤ 4 * c - t * t) (int_sq_nonneg y.im)
    omega
  have hn1_pos : 1 ≤ norm γ1 := norm_pos hP hγ1
  have hn2_pos : 1 ≤ norm γ2 := norm_pos hP hγ2
  have hn_eq : norm γ2 = norm γ1 := by
    by_contra hne
    have hcs_le : ((norm γ2) ^ p - (norm γ1) ^ p) * ((norm γ2) ^ p - (norm γ1) ^ p) ≤
        8 * ((norm γ2) ^ p + (norm γ1) ^ p) := by
      rw [← norm_pow, ← norm_pow, hx_eq]; dsimp [y] at hcs_id hD_nn ⊢; omega
    by_cases hlt : norm γ1 < norm γ2
    · have := pow_gap_gt_eight_sum hn1_pos hlt h5; omega
    · have hgt := pow_gap_gt_eight_sum hn2_pos (by omega : norm γ2 < norm γ1) h5
      have hsym : ((norm γ1) ^ p - (norm γ2) ^ p) * ((norm γ1) ^ p - (norm γ2) ^ p) =
          ((norm γ2) ^ p - (norm γ1) ^ p) * ((norm γ2) ^ p - (norm γ1) ^ p) := by grind
      omega
  have hny_eq : norm (y + ofInt 2) = norm y := by
    rw [← hx_eq]; dsimp [y]; rw [norm_pow, norm_pow, hn_eq]
  have htr_y : trace y = -2 := by
    have := norm_add_two_sub_norm y; omega
  have hγ2_eq : γ2 = -conj γ1 := by
    apply pow_inj_oddQ hP hp_odd
    rw [hK_eq, neg_pow_odd (conj γ1) K, ← hK_eq, ← conj_pow, hx_eq]
    have hsum := add_conj y
    rw [htr_y] at hsum
    apply QInt.ext
    · have := congrArg QInt.re hsum; simp at this ⊢; dsimp [y] at this ⊢; omega
    · simp; rfl
  refine ⟨hγ2_eq, htr_y, ?_⟩
  let s := trace γ1
  let n := norm γ1
  have hluc : lucasP s n p = -2 := by
    dsimp [s, n]; rw [← trace_pow_eq_lucasP γ1 p]; exact htr_y
  have hs_dvd : s ∣ (-2 : Int) := by
    rw [← hluc, hK_eq]; exact trace_dvd_lucasP_odd s n K
  have hs_cases : s = 1 ∨ s = -1 ∨ s = 2 ∨ s = -2 := by
    rcases hs_dvd with ⟨q, hq⟩
    have hq_nz : q ≠ 0 := fun h0 => by rw [h0] at hq; omega
    have hq2 : 1 ≤ q * q := int_nz_sq_ge_one hq_nz
    have hs2_le4 : s * s ≤ 4 := by
      have h4 : (s * q) * (s * q) = 4 := by rw [← hq]; rfl
      have := Int.mul_le_mul_of_nonneg_left hq2 (int_sq_nonneg s)
      have hrew : (s * s) * (q * q) = (s * q) * (s * q) := by grind
      omega
    by_cases hge3 : 3 ≤ s
    · have := int_sq_ge_of_ge (by decide) hge3; omega
    · by_cases hle3 : s ≤ -3
      · have := int_sq_ge_of_le_neg (a := 3) (by decide) hle3; omega
      · have hc : s = -2 ∨ s = -1 ∨ s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases hc with h | h | h | h | h
        · exact .inr (.inr (.inr h))
        · exact .inr (.inl h)
        · rw [h] at hq; omega
        · exact .inl h
        · exact .inr (.inr (.inl h))
  rcases hs_cases with hs1 | hsm1 | hs2 | hsm2
  · exfalso
    rcases hP with ⟨rfl, rfl⟩ | hP_odd
    · unfold s trace at hs1; omega
    · have hn_ge2 : 2 ≤ n := by
        have h4 := four_mul_norm γ1
        change 4 * n = s * s + (4 * c - t * t) * (γ1.im * γ1.im) at h4
        rw [hs1] at h4
        have him_nz : γ1.im ≠ 0 := fun h0 => by rw [h0] at h4; omega
        have := int_nz_sq_ge_one him_nz
        have := Int.mul_le_mul (by omega : 7 ≤ 4 * c - t * t) this (by decide) (by omega)
        omega
      rw [hs1] at hluc
      have hmodn := lucasP_one_mod_n n p (by omega)
      rw [hluc] at hmodn
      rcases hmodn with ⟨q, hq⟩
      have hq_neg : q ≤ -1 := by
        by_cases hq0 : 0 ≤ q
        · have := Int.mul_nonneg (by omega : 0 ≤ n) hq0; omega
        · omega
      have hn_le3 : n ≤ 3 := by
        by_contra hgt3
        have := Int.mul_le_mul (by omega : 4 ≤ n) (by omega : 1 ≤ -q) (by decide) (by omega)
        have hnq : n * (-q) = -(n * q) := by grind
        omega
      have hn_eq3 : n = 3 := by
        by_cases hn2 : n = 2
        · rw [hn2] at hq; omega
        · omega
      rw [hn_eq3, hK_eq] at hluc
      exact lucasP_one_three_odd_ne_neg2 K hluc
  · exfalso
    rcases hP with ⟨rfl, rfl⟩ | hP_odd
    · unfold s trace at hsm1; omega
    · have hn_ge2 : 2 ≤ n := by
        have h4 := four_mul_norm γ1
        change 4 * n = s * s + (4 * c - t * t) * (γ1.im * γ1.im) at h4
        rw [hsm1] at h4
        have him_nz : γ1.im ≠ 0 := fun h0 => by rw [h0] at h4; omega
        have := int_nz_sq_ge_one him_nz
        have := Int.mul_le_mul (by omega : 7 ≤ 4 * c - t * t) this (by decide) (by omega)
        omega
      rw [hsm1, hK_eq] at hluc
      have hpar := (lucasP_neg_one_parity n K).2
      have hluc1 : lucasP 1 n (2 * K + 1) = 2 := by omega
      rcases lucasP_one_mod_n n (2 * K + 1) (by omega) with ⟨q, hq⟩
      rw [hluc1] at hq
      by_cases hq1 : 1 ≤ q
      · have := Int.mul_le_mul hn_ge2 hq1 (by decide) (by omega); omega
      · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ n) (by omega : q ≤ 0); omega
  · exfalso
    -- Express γ1 = 1 + z with z² = ofInt A, A = -D0 * m²:
    have hex_z : ∃ (D0 m : Int) (z : QInt t c),
        (D0 = 2 ∨ D0 = 7 ∨ D0 = 11) ∧ γ1 = 1 + z ∧ conj γ1 = 1 + (-z) ∧
        z ^ (2 : Nat) = ofInt (-D0 * (m * m)) := by
      rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hre1 : γ1.re = 1 := by unfold s trace at hs2; omega
        refine ⟨2, γ1.im, ⟨0, γ1.im⟩, .inl rfl, ?_, ?_, ?_⟩
        · apply QInt.ext <;> simp [hre1]
        · apply QInt.ext <;> simp [hre1]
        · rw [pow_two]; apply QInt.ext <;> simp <;> grind
      · unfold s trace at hs2
        let m := γ1.im / 2
        have him : γ1.im = 2 * m := by dsimp [m]; omega
        have hre : γ1.re = 1 - m := by omega
        refine ⟨7, m, ⟨-m, 2 * m⟩, .inr (.inl rfl), ?_, ?_, ?_⟩
        · apply QInt.ext <;> simp [hre, him] <;> omega
        · apply QInt.ext <;> simp [hre, him] <;> omega
        · rw [pow_two]; apply QInt.ext <;> simp <;> grind
      · unfold s trace at hs2
        let m := γ1.im / 2
        have him : γ1.im = 2 * m := by dsimp [m]; omega
        have hre : γ1.re = 1 - m := by omega
        refine ⟨11, m, ⟨-m, 2 * m⟩, .inr (.inr rfl), ?_, ?_, ?_⟩
        · apply QInt.ext <;> simp [hre, him] <;> omega
        · apply QInt.ext <;> simp [hre, him] <;> omega
        · rw [pow_two]; apply QInt.ext <;> simp <;> grind
    rcases hex_z with ⟨D0, m, z, hD0, hγ1_z, hconj_z, hz2⟩
    let A := -D0 * (m * m)
    have htr_re : ((1 + z) ^ (2 * K + 1) + (1 + (-z)) ^ (2 * K + 1)).re = -2 := by
      rw [← hγ1_z, ← hconj_z, ← hK_eq, ← conj_pow]
      have hadd := add_conj y
      rw [htr_y] at hadd
      have := congrArg QInt.re hadd; simpa [y] using this
    have hp_bin := paired_binomial_even_sum z A hz2 K
    rw [htr_re] at hp_bin
    have hsum_m2 : sumInt K (fun j => Int.ofNat (binom (2 * K + 1) (2 * (j + 1))) * (A ^ (j + 1))) = -2 := by
      omega
    have hA_dvd : A ∣ (-2 : Int) := by
      rw [← hsum_m2]
      apply int_dvd_sumInt
      intro j _
      rw [Int.pow_succ A j]
      exact ⟨Int.ofNat (binom (2 * K + 1) (2 * (j + 1))) * (A ^ j), by grind⟩
    by_cases hm0 : m = 0
    · have hA0 : A = 0 := by dsimp [A]; rw [hm0]; simp
      rw [hA0] at hA_dvd; rcases hA_dvd with ⟨q, hq⟩; omega
    · have hm2_ge1 : 1 ≤ m * m := int_nz_sq_ge_one hm0
      rcases hA_dvd with ⟨q, hq⟩
      have hpos_prod : (D0 * (m * m)) * q = 2 := by
        have hA_def : A = -D0 * (m * m) := rfl
        rw [hA_def] at hq
        have hneg : (-D0 * (m * m)) * q = -((D0 * (m * m)) * q) := by
          rw [Int.neg_mul, Int.neg_mul]
        rw [hneg] at hq; omega
      have hD0_2 : D0 = 2 ∧ m * m = 1 := by
        have hq_pos : 1 ≤ q := by
          by_contra hle0
          have hD0_nn : 0 ≤ D0 * (m * m) := by
            rcases hD0 with rfl | rfl | rfl <;> omega
          have := Int.mul_nonpos_of_nonneg_of_nonpos hD0_nn (by omega : q ≤ 0); omega
        rcases hD0 with rfl | rfl | rfl
        · by_cases hm2_gt : 2 ≤ m * m
          · have := Int.mul_le_mul (by omega : 4 ≤ 2 * (m * m)) hq_pos (by decide) (by omega); omega
          · exact ⟨rfl, by omega⟩
        · have := Int.mul_le_mul (by omega : 7 ≤ 7 * (m * m)) hq_pos (by decide) (by omega); omega
        · have := Int.mul_le_mul (by omega : 11 ≤ 11 * (m * m)) hq_pos (by decide) (by omega); omega
      -- Now p ∣ every binom(p, 2(j+1)), so p ∣ -2, impossible for p ≥ 5!
      have hp_dvd_m2 : Int.ofNat p ∣ (-2 : Int) := by
        rw [← hsum_m2]
        apply int_dvd_sumInt
        intro j hj
        obtain ⟨b_q, hb_q⟩ := prime_dvd_binom_lt hp (r := 2 * (j + 1)) (by omega) (by omega)
        rw [← hK_eq, hb_q, int_ofNat_mul]
        exact ⟨Int.ofNat b_q * (A ^ (j + 1)), by grind⟩
      rcases hp_dvd_m2 with ⟨qp, hqp⟩
      have hp_int5 : 5 ≤ Int.ofNat p := by change (5 : Int) ≤ (p : Int); omega
      by_cases hqp0 : 0 ≤ qp
      · have := Int.mul_nonneg (by omega : 0 ≤ Int.ofNat p) hqp0; omega
      · have := Int.mul_le_mul hp_int5 (by omega : 1 ≤ -qp) (by decide) (by omega)
        have : Int.ofNat p * (-qp) = -(Int.ofNat p * qp) := by grind
        omega
  · exact hsm2

/-- Helper extracting `γ1 = -1 + z` and `∑_{j=1}^K binom(2K+1, 2j) A^j = 0` from `trace γ1 = -2`
    and `trace (γ1^(2K+1)) = -2`. -/
theorem trace_neg2_even_binom_zero {t c : Int} {K : Nat} {γ1 z : QInt t c} {A : Int}
    (hγ1 : γ1 = -1 + z) (hconj : conj γ1 = -1 + (-z)) (hz2 : z ^ (2 : Nat) = ofInt A)
    (htr_p : trace (γ1 ^ (2 * K + 1)) = -2) :
    sumInt K (fun j => Int.ofNat (binom (2 * K + 1) (2 * (j + 1))) * (A ^ (j + 1))) = 0 := by
  have h1 : γ1 = -(1 + (-z)) := by rw [hγ1]; apply QInt.ext <;> simp <;> omega
  have h2 : conj γ1 = -(1 + z) := by rw [hconj]; apply QInt.ext <;> simp <;> omega
  have hsum : ((1 + z) ^ (2 * K + 1) + (1 + (-z)) ^ (2 * K + 1)).re = 2 := by
    have hadd := add_conj (γ1 ^ (2 * K + 1))
    rw [htr_p, conj_pow, h2, h1, neg_pow_odd (1 + (-z)) K, neg_pow_odd (1 + z) K] at hadd
    have := congrArg QInt.re hadd; simp at this ⊢; omega
  have hp_bin := paired_binomial_even_sum z A hz2 K
  rw [hsum] at hp_bin
  omega

/-- **Theorem 1.7 (Unconditional)**: Characterization of `γ₂^p - γ₁^p = 2` across all three rings. -/
theorem thm7_odd_prime_diff_two_all_three :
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
  have odd_disc_kill : ∀ {K : Nat} {D0 m : Int},
      2 ≤ K → (D0 = 7 ∨ D0 = 11) → m ≠ 0 →
      sumInt K (fun j => Int.ofNat (binom (2 * K + 1) (2 * (j + 1))) * ((-D0 * (m * m)) ^ (j + 1))) ≠ 0 := by
    intro K D0 m hK2 hD0 hm0 hsum0
    by_cases hmev : m % 2 = 0
    · obtain ⟨m0, rfl⟩ : ∃ m0, m = 2 * m0 := ⟨m / 2, by omega⟩
      have hm0_nz : m0 ≠ 0 := fun h0 => hm0 (by rw [h0]; simp)
      have hB_nz : -D0 * (m0 * m0) ≠ 0 := by
        have := int_nz_sq_ge_one hm0_nz
        rcases hD0 with rfl | rfl <;> omega
      have hrew : -D0 * ((2 * m0) * (2 * m0)) = 4 * (-D0 * (m0 * m0)) := by grind
      rw [hrew] at hsum0
      exact even_binom_sum_four_mul_ne_zero hK2 hB_nz hsum0
    · -- m is odd ⇒ A = -D0 * m² is odd ⇒ sum % 2 = (2^(2K) - 1) % 2 = 1 ≠ 0!
      let A := -D0 * (m * m)
      have hA_odd : A % 2 = 1 := by
        dsimp [A]
        have hm_mod : (m * m) % 2 = 1 := by
          have hm1 : m % 2 = 1 := by
            have := Int.emod_nonneg m (by decide : (2 : Int) ≠ 0)
            have := Int.emod_lt_of_pos m (by decide : (0 : Int) < 2)
            omega
          rw [Int.mul_emod, hm1]; rfl
        rcases hD0 with rfl | rfl
        · rw [Int.mul_emod]; rw [hm_mod]; decide
        · rw [Int.mul_emod]; rw [hm_mod]; decide
      have hApow_odd : ∀ r : Nat, (A ^ r) % 2 = 1 := by
        intro r; induction r with
        | zero => simp
        | succ r' ih => rw [Int.pow_succ, Int.mul_emod, ih, hA_odd]; rfl
      have hmod2_eq : ∀ L : Nat,
          (sumInt L (fun j => Int.ofNat (binom (2 * K + 1) (2 * (j + 1))) * (A ^ (j + 1)))) % 2 =
          (sumInt L (fun j => Int.ofNat (binom (2 * K + 1) (2 * (j + 1))))) % 2 := by
        intro L; induction L with
        | zero => rfl
        | succ L' ih =>
          rw [sumInt_succ, sumInt_succ, Int.add_emod, ih]
          have hterm : (Int.ofNat (binom (2 * K + 1) (2 * (L' + 1))) * (A ^ (L' + 1))) % 2 =
              (Int.ofNat (binom (2 * K + 1) (2 * (L' + 1)))) % 2 := by
            rw [Int.mul_emod, hApow_odd (L' + 1), Int.mul_one, Int.emod_emod]
          rw [hterm, ← Int.add_emod]
      have hm2 := hmod2_eq K
      rw [hsum0, sum_even_binom_eq_pow2_sub_one K] at hm2
      obtain ⟨d, hd⟩ : ∃ d, 2 * K = d + 1 := ⟨2 * K - 1, by omega⟩
      rw [hd, Int.pow_succ] at hm2
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: ZOmega7
    intro p γ1 γ2 hp h5 hγ1 hγ2
    have hp_odd := prime_ge_five_odd hp h5
    obtain ⟨K, hK_eq⟩ : ∃ K, p = 2 * K + 1 := ⟨p / 2, by omega⟩
    constructor
    · intro heq
      have ⟨hγ2_eq, htr_p, htr1⟩ := diff_two_reduce_to_trace_neg2 param_omega7 hp h5 hγ1 hγ2 heq
      unfold trace at htr1
      let m := γ1.im / 2
      have him : γ1.im = 2 * m := by dsimp [m]; omega
      have hre : γ1.re = -1 - m := by omega
      let z : ZOmega7 := ⟨-m, 2 * m⟩
      have hγ1_z : γ1 = -1 + z := by apply QInt.ext <;> simp [z, hre, him] <;> omega
      have hconj_z : conj γ1 = -1 + (-z) := by apply QInt.ext <;> simp [z, hre, him] <;> omega
      have hz2 : z ^ (2 : Nat) = ofInt (-7 * (m * m)) := by
        rw [pow_two]; apply QInt.ext <;> simp [z] <;> grind
      rw [hK_eq] at htr_p
      have hsum0 := trace_neg2_even_binom_zero hγ1_z hconj_z hz2 htr_p
      by_cases hm0 : m = 0
      · have h1 : γ1 = -1 := QInt.ext (by simp [hre, hm0]) (by simp [him, hm0])
        exact ⟨h1, by rw [hγ2_eq, h1]; decide⟩
      · exact absurd hsum0 (odd_disc_kill (by omega) (.inl rfl) hm0)
    · rintro ⟨rfl, rfl⟩
      rw [hK_eq, one_pow, neg_pow_odd 1 K, one_pow]; decide
  · -- Part 2: ZOmega11
    intro p γ1 γ2 hp h5 hγ1 hγ2
    have hp_odd := prime_ge_five_odd hp h5
    obtain ⟨K, hK_eq⟩ : ∃ K, p = 2 * K + 1 := ⟨p / 2, by omega⟩
    constructor
    · intro heq
      have ⟨hγ2_eq, htr_p, htr1⟩ := diff_two_reduce_to_trace_neg2 param_omega11 hp h5 hγ1 hγ2 heq
      unfold trace at htr1
      let m := γ1.im / 2
      have him : γ1.im = 2 * m := by dsimp [m]; omega
      have hre : γ1.re = -1 - m := by omega
      let z : ZOmega11 := ⟨-m, 2 * m⟩
      have hγ1_z : γ1 = -1 + z := by apply QInt.ext <;> simp [z, hre, him] <;> omega
      have hconj_z : conj γ1 = -1 + (-z) := by apply QInt.ext <;> simp [z, hre, him] <;> omega
      have hz2 : z ^ (2 : Nat) = ofInt (-11 * (m * m)) := by
        rw [pow_two]; apply QInt.ext <;> simp [z] <;> grind
      rw [hK_eq] at htr_p
      have hsum0 := trace_neg2_even_binom_zero hγ1_z hconj_z hz2 htr_p
      by_cases hm0 : m = 0
      · have h1 : γ1 = -1 := QInt.ext (by simp [hre, hm0]) (by simp [him, hm0])
        exact ⟨h1, by rw [hγ2_eq, h1]; decide⟩
      · exact absurd hsum0 (odd_disc_kill (by omega) (.inr rfl) hm0)
    · rintro ⟨rfl, rfl⟩
      rw [hK_eq, one_pow, neg_pow_odd 1 K, one_pow]; decide
  · -- Part 3: ZSqrtNeg2 at p = 5
    intro γ1 γ2 hγ1 hγ2
    have hp5 : IsNatPrime 5 := by
      refine ⟨by decide, ?_⟩
      intro d hd
      have hpos : 0 < d := by
        by_contra h0
        have hz : d = 0 := by omega
        rw [hz] at hd
        rcases hd with ⟨k, hk⟩
        omega
      have hle := Nat.le_of_dvd (by decide) hd
      have hc : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · rcases hd with ⟨k, hk⟩; omega
      · rcases hd with ⟨k, hk⟩; omega
      · rcases hd with ⟨k, hk⟩; omega
      · exact .inr rfl
    constructor
    · intro heq
      have ⟨hγ2_eq, htr_p, htr1⟩ := diff_two_reduce_to_trace_neg2 param_sqrt2 hp5 (by decide) hγ1 hγ2 heq
      have hre : γ1.re = -1 := by unfold trace at htr1; omega
      let m := γ1.im
      let z : ZSqrtNeg2 := ⟨0, m⟩
      have hγ1_z : γ1 = -1 + z := by apply QInt.ext <;> simp [z, m, hre]
      have hconj_z : conj γ1 = -1 + (-z) := by apply QInt.ext <;> simp [z, m, hre]
      have hz2 : z ^ (2 : Nat) = ofInt (-2 * (m * m)) := by
        rw [pow_two]; apply QInt.ext <;> simp [z] <;> grind
      have hsum0 := trace_neg2_even_binom_zero (K := 2) hγ1_z hconj_z hz2 htr_p
      simp [sumInt, binom, Int.pow_succ] at hsum0
      have hfac : m * m * (m - 1) * (m + 1) = 0 := by grind
      rcases Int.mul_eq_zero.mp hfac with hm21 | hmp1
      · rcases Int.mul_eq_zero.mp hm21 with hmm | hm1
        · have hm0 : m = 0 := int_sq_eq_zero hmm
          have h1 : γ1 = ⟨-1, 0⟩ := QInt.ext hre hm0
          exact .inl ⟨h1, by rw [hγ2_eq, h1]; decide⟩
        · have hm_1 : m = 1 := by omega
          have h1 : γ1 = ⟨-1, 1⟩ := QInt.ext hre hm_1
          exact .inr (.inl ⟨h1, by rw [hγ2_eq, h1]; decide⟩)
      · have hm_m1 : m = -1 := by omega
        have h1 : γ1 = ⟨-1, -1⟩ := QInt.ext hre hm_m1
        exact .inr (.inr ⟨h1, by rw [hγ2_eq, h1]; decide⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  · -- Part 4: ZSqrtNeg2 for p = 4k + 3 ≥ 7
    intro p γ1 γ2 hp h7 ⟨k0, hp_4k3⟩ hγ1 hγ2
    have hK_eq : p = 2 * (2 * k0 + 1) + 1 := by omega
    constructor
    · intro heq
      have ⟨hγ2_eq, htr_p, htr1⟩ := diff_two_reduce_to_trace_neg2 param_sqrt2 hp (by omega) hγ1 hγ2 heq
      have hre : γ1.re = -1 := by unfold trace at htr1; omega
      let m := γ1.im
      let z : ZSqrtNeg2 := ⟨0, m⟩
      have hγ1_z : γ1 = -1 + z := by apply QInt.ext <;> simp [z, m, hre]
      have hconj_z : conj γ1 = -1 + (-z) := by apply QInt.ext <;> simp [z, m, hre]
      have hz2 : z ^ (2 : Nat) = ofInt (-2 * (m * m)) := by
        rw [pow_two]; apply QInt.ext <;> simp [z] <;> grind
      rw [hK_eq] at htr_p
      have hsum0 := trace_neg2_even_binom_zero (K := 2 * k0 + 1) hγ1_z hconj_z hz2 htr_p
      by_cases hm0 : m = 0
      · have h1 : γ1 = -1 := QInt.ext hre hm0
        exact ⟨h1, by rw [hγ2_eq, h1]; decide⟩
      · exfalso
        by_cases hmev : m % 2 = 0
        · obtain ⟨m0, hm2⟩ : ∃ m0, m = 2 * m0 := ⟨m / 2, by omega⟩
          have hm0_nz : m0 ≠ 0 := fun h0 => hm0 (by rw [hm2, h0]; simp)
          have hB_nz : -2 * (m0 * m0) ≠ 0 := by have := int_nz_sq_ge_one hm0_nz; omega
          have hrew : -2 * (m * m) = 4 * (-2 * (m0 * m0)) := by rw [hm2]; grind
          rw [hrew] at hsum0
          exact even_binom_sum_four_mul_ne_zero (K := 2 * k0 + 1) (by omega) hB_nz hsum0
        · -- m is odd: j = 1 term is 2 mod 4, while all j ≥ 2 terms have A^(j) divisible by 4!
          let A := -2 * (m * m)
          rw [sumInt_shift_one (2 * k0)] at hsum0
          have h4_tail : (4 : Int) ∣
              sumInt (2 * k0) (fun j =>
                Int.ofNat (binom (2 * (2 * k0 + 1) + 1) (2 * (j + 2))) * (A ^ (j + 2))) := by
            apply int_dvd_sumInt
            intro j _
            have hApow : A ^ (j + 2) = 4 * ((m * m) * (m * m) * (A ^ j)) := by
              rw [Int.pow_succ, Int.pow_succ]; dsimp [A]; grind
            rw [hApow]
            exact ⟨Int.ofNat (binom (2 * (2 * k0 + 1) + 1) (2 * (j + 2))) *
              ((m * m) * (m * m) * (A ^ j)), by grind⟩
          rcases h4_tail with ⟨R4, hR4⟩
          have hb2_odd : (binom (2 * (2 * k0 + 1) + 1) 2) % 2 = 1 := by
            have hsb := succ_mul_binom (4 * k0 + 2) 1
            rw [binom_one_right] at hsb
            have hrhs : (4 * k0 + 2 + 1) * (4 * k0 + 2) =
                2 * (2 * (4 * k0 * k0 + 5 * k0 + 1) + 1) := by grind
            have hidx : 4 * k0 + 2 + 1 = 2 * (2 * k0 + 1) + 1 := by omega
            rw [hrhs, hidx] at hsb
            change 2 * binom (2 * (2 * k0 + 1) + 1) 2 =
                2 * (2 * (4 * k0 * k0 + 5 * k0 + 1) + 1) at hsb
            omega
          have hA1 : A ^ (1 : Nat) = -2 * (m * m) := by simp [Int.pow_succ, A]
          change Int.ofNat (binom (2 * (2 * k0 + 1) + 1) 2) * (A ^ (1 : Nat)) +
              sumInt (2 * k0) (fun j =>
                Int.ofNat (binom (2 * (2 * k0 + 1) + 1) (2 * (j + 2))) * (A ^ (j + 2))) = 0 at hsum0
          rw [hA1, hR4] at hsum0
          have hm_odd : (m * m) % 2 = 1 := by
            have hm1 : m % 2 = 1 := by
              have := Int.emod_nonneg m (by decide : (2 : Int) ≠ 0)
              have := Int.emod_lt_of_pos m (by decide : (0 : Int) < 2)
              omega
            rw [Int.mul_emod, hm1]; rfl
          have hprod_odd : (Int.ofNat (binom (2 * (2 * k0 + 1) + 1) 2) * (m * m)) % 2 = 1 := by
            rw [Int.mul_emod, hm_odd]
            have hb_int : (Int.ofNat (binom (2 * (2 * k0 + 1) + 1) 2)) % 2 = 1 := by
              change ((binom (2 * (2 * k0 + 1) + 1) 2 : Nat) : Int) % 2 = 1; omega
            rw [hb_int]; rfl
          have hrew2 : Int.ofNat (binom (2 * (2 * k0 + 1) + 1) 2) * (-2 * (m * m)) =
              -2 * (Int.ofNat (binom (2 * (2 * k0 + 1) + 1) 2) * (m * m)) := by grind
          rw [hrew2] at hsum0
          let P0 := Int.ofNat (binom (2 * (2 * k0 + 1) + 1) 2) * (m * m)
          change P0 % 2 = 1 at hprod_odd
          change -2 * P0 + 4 * R4 = 0 at hsum0
          omega
    · rintro ⟨rfl, rfl⟩
      rw [hK_eq, one_pow, neg_pow_odd 1 (2 * k0 + 1), one_pow]; decide

/-! ### Section 3: Mixed `{3, p}` Impossibility When `IsCoprimeQ β (ofInt 3)` (Theorem 1.8) -/

private theorem int_pow_mul_nat' (x : Int) (a : Nat) :
    ∀ b : Nat, (x ^ a) ^ b = x ^ (a * b)
  | 0 => by simp
  | b + 1 => by rw [Int.pow_succ, int_pow_mul_nat' x a b, ← int_pow_add, Nat.mul_succ]

private theorem succ_pow_sub_ge_five {R : Int} (hR : 1 ≤ R) :
    ∀ p : Nat, 5 ≤ p → 5 * (R ^ (p - 1)) ≤ (R + 1) ^ p - R ^ p
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by
    change 5 * (R ^ (4 : Nat)) ≤ (R + 1) ^ (5 : Nat) - R ^ (5 : Nat)
    have hexp : (R + 1) ^ (5 : Nat) - R ^ (5 : Nat) - 5 * (R ^ (4 : Nat)) =
        10 * (R ^ (3 : Nat)) + 10 * (R ^ (2 : Nat)) + 5 * R + 1 := by
      simp [Int.pow_succ]; grind
    have h3 := int_pow_ge_one hR 3
    have h2 := int_pow_ge_one hR 2
    omega
  | k + 6, _ => by
    have ih := succ_pow_sub_ge_five hR (k + 5) (by omega)
    have hs1 : (k + 5) - 1 = k + 4 := by omega
    rw [hs1] at ih
    have hdecomp : (R + 1) ^ (k + 6) - R ^ (k + 6) =
        (R + 1) * ((R + 1) ^ (k + 5) - R ^ (k + 5)) + R ^ (k + 5) := by
      rw [Int.pow_succ (R + 1) (k + 5), Int.pow_succ R (k + 5)]; grind
    have hmul : R * (5 * (R ^ (k + 4))) ≤ (R + 1) * ((R + 1) ^ (k + 5) - R ^ (k + 5)) :=
      Int.mul_le_mul (by omega) ih (by have := int_pow_ge_one hR (k + 4); omega) (by omega)
    have hrew : R * (5 * (R ^ (k + 4))) = 5 * (R ^ (k + 5)) := by
      rw [Int.pow_succ R (k + 4)]; grind
    have hpos5 := int_pow_ge_one hR (k + 5)
    have hs2 : (k + 6) - 1 = k + 5 := by omega
    rw [hs2, hdecomp]; omega

private theorem pred_pow_sub_ge_three {R : Int} (hR : 4 ≤ R) :
    ∀ p : Nat, 5 ≤ p → 3 * (R ^ (p - 1)) ≤ R ^ p - (R - 1) ^ p
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by
    change 3 * (R ^ (4 : Nat)) ≤ R ^ (5 : Nat) - (R - 1) ^ (5 : Nat)
    let u := R - 4
    have hu0 : 0 ≤ u := by dsimp [u]; omega
    have huR : R = u + 4 := by dsimp [u]; omega
    rw [huR]
    have hexp : (u + 4) ^ (5 : Nat) - ((u + 4) - 1) ^ (5 : Nat) - 3 * ((u + 4) ^ (4 : Nat)) =
        2 * (u * u * u * u) + 22 * (u * u * u) + 82 * (u * u) + 107 * u + 13 := by
      simp [Int.pow_succ]; grind
    have hu2 : 0 ≤ u * u := int_sq_nonneg u
    have hu3 : 0 ≤ u * u * u := Int.mul_nonneg hu2 hu0
    have hu4 : 0 ≤ u * u * u * u := Int.mul_nonneg hu3 hu0
    omega
  | k + 6, _ => by
    have ih := pred_pow_sub_ge_three hR (k + 5) (by omega)
    have hs1 : (k + 5) - 1 = k + 4 := by omega
    rw [hs1] at ih
    have hdecomp : R ^ (k + 6) - (R - 1) ^ (k + 6) =
        R * (R ^ (k + 5) - (R - 1) ^ (k + 5)) + (R - 1) ^ (k + 5) := by
      rw [Int.pow_succ R (k + 5), Int.pow_succ (R - 1) (k + 5)]; grind
    have hmul : R * (3 * (R ^ (k + 4))) ≤ R * (R ^ (k + 5) - (R - 1) ^ (k + 5)) :=
      Int.mul_le_mul_of_nonneg_left ih (by omega)
    have hrew : R * (3 * (R ^ (k + 4))) = 3 * (R ^ (k + 5)) := by
      rw [Int.pow_succ R (k + 4)]; grind
    have hpos_rm1 : 1 ≤ (R - 1) ^ (k + 5) := int_pow_ge_one (by omega) (k + 5)
    have hs2 : (k + 6) - 1 = k + 5 := by omega
    rw [hs2, hdecomp]; omega

private theorem sq_squeeze_core {m : Nat} {r1 K M : Int}
    (hm2 : 2 ≤ m) (hr2 : 2 ≤ r1) (hnotsmall : ¬(m = 2 ∧ (r1 = 2 ∨ r1 = 3)))
    (hK_def : K = r1 ^ m) (hM_def : M = r1 * (K * K)) :
    16 * r1 ≤ K * K ∧
    36 * M * ((M + 3) * (M + 3)) < (4 * (K * K * K * K)) * (4 * (K * K * K * K)) ∧
    36 * M * ((M + 3) * (M + 3)) <
      (3 * (K * K * K * K) + 3 * M) * (3 * (K * K * K * K) + 3 * M) := by
  have hK_ge_r2 : r1 * r1 ≤ K := by
    obtain ⟨d, rfl⟩ : ∃ d, m = 2 + d := ⟨m - 2, by omega⟩
    rw [hK_def, int_pow_add]
    have h2 : r1 ^ (2 : Nat) = r1 * r1 := by simp [Int.pow_succ]
    rw [h2]
    have hd1 : 1 ≤ r1 ^ d := int_pow_ge_one (by omega) d
    have := Int.mul_le_mul_of_nonneg_left hd1 (int_sq_nonneg r1)
    omega
  have hr3_ge8 : 8 ≤ r1 * r1 * r1 := by
    have h4 : 4 ≤ r1 * r1 := int_sq_ge_of_ge (by decide) hr2
    have := Int.mul_le_mul h4 hr2 (by decide) (by omega); omega
  have hKK_ge_4r3 : 4 * (r1 * r1 * r1) ≤ K * K ∧ 16 * r1 ≤ K * K := by
    by_cases hr4 : 4 ≤ r1
    · have h1 : 4 * r1 ≤ r1 * r1 := Int.mul_le_mul_of_nonneg_right hr4 (by omega)
      have hKK : (r1 * r1) * (r1 * r1) ≤ K * K :=
        Int.mul_le_mul hK_ge_r2 hK_ge_r2 (int_sq_nonneg r1) (by have := int_sq_nonneg r1; omega)
      have h4r3 : 4 * (r1 * r1 * r1) ≤ (r1 * r1) * (r1 * r1) := by
        have := Int.mul_le_mul_of_nonneg_right h1 (int_sq_nonneg r1); grind
      have h16 : 16 * r1 ≤ 4 * (r1 * r1 * r1) := by
        have hr2_ge16 : 16 ≤ r1 * r1 := int_sq_ge_of_ge (by decide) hr4
        have := Int.mul_le_mul_of_nonneg_right hr2_ge16 (by omega : 0 ≤ r1); grind
      exact ⟨by omega, by omega⟩
    · have hm3 : 3 ≤ m := by omega
      obtain ⟨d, hd⟩ : ∃ d, m = 3 + d := ⟨m - 3, by omega⟩
      have hK_ge_r3 : r1 * r1 * r1 ≤ K := by
        rw [hK_def, hd, int_pow_add]
        have h3 : r1 ^ (3 : Nat) = r1 * r1 * r1 := by simp [Int.pow_succ]
        rw [h3]
        have hd1 : 1 ≤ r1 ^ d := int_pow_ge_one (by omega) d
        have := Int.mul_le_mul_of_nonneg_left hd1 (by omega : 0 ≤ r1 * r1 * r1)
        omega
      have hKK : (r1 * r1 * r1) * (r1 * r1 * r1) ≤ K * K :=
        Int.mul_le_mul hK_ge_r3 hK_ge_r3 (by omega) (by omega)
      have h8mul : 8 * (r1 * r1 * r1) ≤ (r1 * r1 * r1) * (r1 * r1 * r1) :=
        Int.mul_le_mul_of_nonneg_right hr3_ge8 (by omega)
      have h16 : 16 * r1 ≤ 4 * (r1 * r1 * r1) := by
        have h4 : 4 ≤ r1 * r1 := int_sq_ge_of_ge (by decide) hr2
        have := Int.mul_le_mul_of_nonneg_left h4 (by omega : 0 ≤ 4 * r1); grind
      exact ⟨by omega, by omega⟩
  have hK_ge8 : 8 ≤ K := by
    by_cases hr4 : 4 ≤ r1
    · have : 16 ≤ r1 * r1 := int_sq_ge_of_ge (by decide) hr4; omega
    · have hm3 : 3 ≤ m := by omega
      obtain ⟨d, hd⟩ : ∃ d, m = 3 + d := ⟨m - 3, by omega⟩
      rw [hK_def, hd, int_pow_add]
      have h3 : r1 ^ (3 : Nat) = r1 * r1 * r1 := by simp [Int.pow_succ]
      rw [h3]
      have hd1 : 1 ≤ r1 ^ d := int_pow_ge_one (by omega) d
      have := Int.mul_le_mul hr3_ge8 hd1 (by decide) (by omega); omega
  have hM_ge128 : 128 ≤ M := by
    rw [hM_def]
    have hKK64 : 64 ≤ K * K := int_sq_ge_of_ge (by decide) hK_ge8
    have := Int.mul_le_mul hr2 hKK64 (by decide) (by omega); omega
  have hKK_pos : 0 < K * K := Int.mul_pos (by omega) (by omega)
  have hK6_nn : 0 ≤ (K * K) * (K * K) * (K * K) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have h4M3_le_K8 : 4 * (M * M * M) ≤ (K * K * K * K) * (K * K * K * K) := by
    have hmul := Int.mul_le_mul_of_nonneg_right hKK_ge_4r3.1 hK6_nn
    have hl : 4 * (r1 * r1 * r1) * ((K * K) * (K * K) * (K * K)) = 4 * (M * M * M) := by
      rw [hM_def]; grind
    have hr : (K * K) * ((K * K) * (K * K) * (K * K)) = (K * K * K * K) * (K * K * K * K) := by grind
    rw [hl, hr] at hmul; exact hmul
  have hM2_ge : 128 * M ≤ M * M := Int.mul_le_mul_of_nonneg_right hM_ge128 (by omega)
  have hM3_ge : 128 * (M * M) ≤ M * M * M := by
    have hmul := Int.mul_le_mul_of_nonneg_right hM_ge128 (int_sq_nonneg M)
    have hrew1 : 128 * (M * M) = 128 * M * M := by grind
    have hrew2 : M * (M * M) = M * M * M := by grind
    omega
  have hexp_lhs : 36 * M * ((M + 3) * (M + 3)) = 36 * (M * M * M) + 216 * (M * M) + 324 * M := by grind
  have hexp_rhs1 : (4 * (K * K * K * K)) * (4 * (K * K * K * K)) =
      16 * ((K * K * K * K) * (K * K * K * K)) := by grind
  have h16M_le_K4 : 16 * M ≤ K * K * K * K := by
    rw [hM_def]
    have := Int.mul_le_mul_of_nonneg_right hKK_ge_4r3.2 (by omega : 0 ≤ K * K)
    grind
  have h288M2 : 288 * (M * M) ≤ 18 * ((K * K * K * K) * M) := by
    have := Int.mul_le_mul_of_nonneg_right h16M_le_K4 (by omega : 0 ≤ 18 * M)
    grind
  have hexp_rhs2 : (3 * (K * K * K * K) + 3 * M) * (3 * (K * K * K * K) + 3 * M) =
      9 * ((K * K * K * K) * (K * K * K * K)) + 18 * ((K * K * K * K) * M) + 9 * (M * M) := by
    grind
  refine ⟨hKK_ge_4r3.2, ?_, ?_⟩
  · rw [hexp_lhs, hexp_rhs1]; omega
  · rw [hexp_lhs, hexp_rhs2]; omega

/-- **Theorem 1.8 (Unconditional)**: Mixed `{3, p}` impossibility `ε α³ + δ β^p ≠ 1` when `gcd(β, 3) = 1`. -/
theorem thm8_no_mixed_3_p_coprime_three {t c : Int} (hP : IsThreeRingParam t c)
    {p : Nat} {ε δ : Int} {α β : QInt t c}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hcop3 : IsCoprimeQ β (ofInt 3)) :
    ofInt ε * (α ^ (3 : Nat)) + ofInt δ * (β ^ p) ≠ 1 := by
  intro heq
  have hp_odd : p % 2 = 1 := prime_ge_five_odd hp h5
  let ξ := ofInt ε * α
  let η := ofInt (-δ) * β
  have hξ_nz : ξ ≠ 0 := by
    intro h0; rcases mul_eq_zero hP h0 with h1 | h2
    · rcases hε with rfl | rfl <;> (have := congrArg QInt.re h1; simp at this)
    · exact hα h2
  have hη_nz : η ≠ 0 := by
    intro h0; rcases mul_eq_zero hP h0 with h1 | h2
    · rcases hδ with rfl | rfl <;> (have := congrArg QInt.re h1; simp at this)
    · exact hβ h2
  have hfac : (ξ - 1) * (ξ ^ (2 : Nat) + ξ + 1) = η ^ p := by
    have h1 : (ξ - 1) * (ξ ^ (2 : Nat) + ξ + 1) = ξ ^ (3 : Nat) - 1 := by
      rw [pow_two, pow_three]; apply QInt.ext <;> simp <;> grind
    have hξ3 : ξ ^ (3 : Nat) = ofInt ε * (α ^ (3 : Nat)) := by
      rw [pow_three ξ, pow_three α]
      rcases hε with rfl | rfl <;> (dsimp [ξ]; apply QInt.ext <;> simp <;> grind)
    have hηp : η ^ p = -(ofInt δ * (β ^ p)) := by
      dsimp [η]
      obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
      rcases hδ with rfl | rfl
      · change (ofInt (-1) * β) ^ (2 * m + 1) = -(ofInt 1 * (β ^ (2 * m + 1)))
        rw [neg_one_mul, neg_pow_odd, show (ofInt 1 : QInt t c) = 1 from rfl, one_mul]
      · change (ofInt 1 * β) ^ (2 * m + 1) = -(ofInt (-1) * (β ^ (2 * m + 1)))
        rw [show (ofInt 1 : QInt t c) = 1 from rfl, one_mul, neg_one_mul, neg_neg]
    rw [h1, hξ3, hηp]
    apply QInt.ext
    · have := congrArg QInt.re heq; simp at this ⊢; omega
    · have := congrArg QInt.im heq; simp at this ⊢; omega
  have hcopAB : IsCoprimeQ (ξ - 1) (ξ ^ (2 : Nat) + ξ + 1) := by
    rw [isCoprimeQ_iff_no_common_nonunit hP]
    intro d hdA hdB
    have hd3 : DvdQ d (ofInt 3) := by
      have hid3 : (ofInt 3 : QInt t c) = (ξ ^ (2 : Nat) + ξ + 1) - (ξ + ofInt 2) * (ξ - 1) := by
        rw [pow_two]; apply QInt.ext <;> simp <;> grind
      rw [hid3]; exact dvdQ_sub hdB (dvdQ_mul_left (ξ + ofInt 2) hdA)
    have hd_ηp : DvdQ d (η ^ p) := by rw [← hfac]; exact dvdQ_mul_right _ hdA
    have hd_βp : DvdQ d (β ^ p) := by
      have hβp : β ^ p = ofInt ((-δ) ^ p) * (η ^ p) := by
        dsimp [η]; rw [mul_pow, ← ofInt_pow, ← mul_assoc, ← ofInt_mul]
        have : ((-δ) ^ p) * ((-δ) ^ p) = 1 := by
          have : ((-δ) * (-δ)) = 1 := by rcases hδ with rfl | rfl <;> rfl
          have hsq : ∀ k : Nat, ((-δ) ^ k) * ((-δ) ^ k) = ((-δ) * (-δ)) ^ k := by
            intro k; induction k with
            | zero => simp
            | succ j ih => rw [Int.pow_succ, Int.pow_succ]; grind
          rw [hsq p, this, int_one_pow]
        rw [this]; exact (one_mul _).symm
      rw [hβp]; exact dvdQ_mul_left _ hd_ηp
    have hcop_βp3 : IsCoprimeQ (β ^ p) (ofInt 3) :=
      isCoprimeQ_symm (coprimeQ_pow_right (isCoprimeQ_symm hcop3) p)
    exact (isCoprimeQ_iff_no_common_nonunit hP _ _).mp hcop_βp3 d hd_βp hd3
  obtain ⟨γ1, γ2, hA_pow, hB_pow⟩ :=
    coprimeQ_mul_eq_odd_pow hP (by omega : 1 ≤ p) hp_odd hcopAB hη_nz hfac
  have hηp_nz : η ^ p ≠ 0 := pow_ne_zero hP hη_nz p
  have hA_nz : ξ - 1 ≠ 0 := fun h0 => hηp_nz (by rw [← hfac, h0, zero_mul])
  have hB_nz : ξ ^ (2 : Nat) + ξ + 1 ≠ 0 := fun h0 => hηp_nz (by rw [← hfac, h0, mul_zero])
  have hγ1_nz : γ1 ≠ 0 := fun h0 => hA_nz (by
    rw [hA_pow, h0]; obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩; rw [pow_succ, mul_zero])
  have hγ2_nz : γ2 ≠ 0 := fun h0 => hB_nz (by
    rw [hB_pow, h0]; obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩; rw [pow_succ, mul_zero])
  let z := ξ - 1
  let r1 := norm γ1
  let r2 := norm γ2
  have hr1_pos : 1 ≤ r1 := norm_pos hP hγ1_nz
  have hr2_pos : 1 ≤ r2 := norm_pos hP hγ2_nz
  have hM_eq : norm z = r1 ^ p := by dsimp [z, r1]; rw [hA_pow, norm_pow]
  have hz_B : ξ ^ (2 : Nat) + ξ + 1 = z ^ (2 : Nat) + ofInt 3 * z + ofInt 3 := by
    rw [pow_two ξ, pow_two z]; dsimp [z]; apply QInt.ext <;> simp <;> grind
  let s := trace z
  have hr2_eq : r2 ^ p =
      (norm z) * (norm z) + (3 * s + 3) * (norm z) + 3 * (s * s) + 9 * s + 9 := by
    have hnB : norm (ξ ^ (2 : Nat) + ξ + 1) = r2 ^ p := by
      rw [hB_pow, norm_pow]
    rw [hz_B, pow_two] at hnB
    rw [← hnB]; dsimp [s]; unfold norm trace; simp; grind
  by_cases hr1_eq1 : r1 = 1
  · have huz : IsUnitQ z := (isUnitQ_iff_norm_eq_one hP z).mpr (by rw [hM_eq, hr1_eq1, int_one_pow])
    rcases (isUnitQ_iff_pm_one hP z).mp huz with hz1 | hzm1
    · have hs2 : s = 2 := by dsimp [s]; rw [hz1]; unfold trace; simp
      have hnz1 : norm z = 1 := by rw [hz1, norm_one]
      rw [hs2, hnz1] at hr2_eq
      change r2 ^ p = 49 at hr2_eq
      by_cases hr2_ge3 : 3 ≤ r2
      · obtain ⟨d, rfl⟩ : ∃ d, p = 5 + d := ⟨p - 5, by omega⟩
        rw [int_pow_add] at hr2_eq
        have h35 : (3 : Int) ^ (5 : Nat) ≤ r2 ^ (5 : Nat) := int_pow_ge_of_ge (by decide) hr2_ge3 5
        have hd1 := int_pow_ge_one (by omega : 1 ≤ r2) d
        have : (3 : Int) ^ (5 : Nat) = 243 := by decide
        have := Int.mul_le_mul (by omega : 243 ≤ r2 ^ (5 : Nat)) hd1 (by decide) (by omega)
        omega
      · have hr2_12 : r2 = 1 ∨ r2 = 2 := by omega
        rcases hr2_12 with hr2_1 | hr2_2
        · rw [hr2_1, int_one_pow] at hr2_eq; omega
        · rw [hr2_2] at hr2_eq
          by_cases hp5 : p = 5
          · subst hp5; revert hr2_eq; decide
          · obtain ⟨d, rfl⟩ : ∃ d, p = 6 + d := ⟨p - 6, by omega⟩
            rw [int_pow_add] at hr2_eq
            have hd1 := int_pow_ge_one (by decide : (1 : Int) ≤ 2) d
            have h26 : (2 : Int) ^ (6 : Nat) = 64 := by decide
            rw [h26] at hr2_eq; omega
    · apply hξ_nz
      apply QInt.ext
      · have := congrArg QInt.re hzm1; simp [z] at this ⊢; omega
      · have := congrArg QInt.im hzm1; simp [z] at this ⊢; omega
  · have hr1_ge2 : 2 ≤ r1 := by omega
    let M := norm z
    let R := r1 * r1
    have hR_ge4 : 4 ≤ R := int_sq_ge_of_ge (by decide) hr1_ge2
    have hM_ge32 : 32 ≤ M := by
      dsimp [M]; rw [hM_eq]
      obtain ⟨d, hd⟩ : ∃ d, p = 5 + d := ⟨p - 5, by omega⟩
      rw [hd, int_pow_add]
      have h25 := int_pow_ge_of_ge (by decide : (0 : Int) ≤ 2) hr1_ge2 5
      have hd1 := int_pow_ge_one (by omega : 1 ≤ r1) d
      have : (2 : Int) ^ (5 : Nat) = 32 := by decide
      have := Int.mul_le_mul (by omega : 32 ≤ r1 ^ (5 : Nat)) hd1 (by decide) (by omega)
      omega
    have hs2_le_4M : s * s ≤ 4 * M := by
      have hD := disc_bounds_of_param hP
      have h4 := four_mul_norm z
      have := Int.mul_nonneg (by omega : 0 ≤ 4 * c - t * t) (int_sq_nonneg z.im)
      dsimp [s, M]; omega
    have hRp_eq_M2 : R ^ p = M * M := by
      dsimp [R, M]; rw [hM_eq]
      have hsq : ∀ (x : Int) (k : Nat), (x * x) ^ k = (x ^ k) * (x ^ k) := by
        intro x k; induction k with
        | zero => simp
        | succ j ih => rw [Int.pow_succ, Int.pow_succ, ih]; grind
      exact hsq r1 p
    have hr2_ne_R : r2 ≠ R := by
      intro heqR
      have hdiff0 : (3 * s + 3) * M + 3 * (s * s) + 9 * s + 9 = 0 := by
        rw [heqR, hRp_eq_M2] at hr2_eq; dsimp [M] at hr2_eq ⊢; omega
      by_cases hs_nn : 0 ≤ s
      · have := Int.mul_nonneg (by omega : 0 ≤ 3 * s + 3) (by omega : 0 ≤ M)
        have := int_sq_nonneg s; omega
      · by_cases hs_gt_m4 : -3 ≤ s
        · have hc : s = -1 ∨ s = -2 ∨ s = -3 := by omega
          rcases hc with h | h | h <;> (rw [h] at hdiff0; omega)
        · have hs_le_m4 : s ≤ -4 := by omega
          have hmul4 : (3 * s + 3) * (4 * M) ≤ (3 * s + 3) * (s * s) := by
            have hneg : 0 ≤ -(3 * s + 3) := by omega
            have := Int.mul_le_mul_of_nonneg_left hs2_le_4M hneg; grind
          have h4diff : (3 * s + 3) * (4 * M) + 12 * (s * s) + 36 * s + 36 = 0 := by grind
          have hcubic : (3 * s + 3) * (s * s) + 12 * (s * s) + 36 * s + 36 =
              3 * ((s + 4) * (s * s + s + 8)) - 60 := by grind
          have hquad_pos : 0 ≤ s * s + s + 8 := by
            have h4q : 4 * (s * s + s + 8) = (2 * s + 1) * (2 * s + 1) + 31 := by grind
            have := int_sq_nonneg (2 * s + 1); omega
          have hprod_np : (s + 4) * (s * s + s + 8) ≤ 0 :=
            Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hquad_pos
          omega
    obtain ⟨m, hm_eq⟩ : ∃ m : Nat, p = 2 * m + 1 := ⟨p / 2, by omega⟩
    have hm2 : 2 ≤ m := by omega
    have hbounds : (R - 1) ^ p < r2 ^ p ∧ r2 ^ p < (R + 1) ^ p := by
      by_cases hsmall : m = 2 ∧ (r1 = 2 ∨ r1 = 3)
      · rcases hsmall with ⟨rfl, hr1_2 | hr1_3⟩
        · have hp5 : p = 5 := by omega
          subst hp5
          have hM32 : M = 32 := by dsimp [M]; rw [hM_eq, hr1_2]; decide
          have hR4 : R = 4 := by dsimp [R]; rw [hr1_2]; rfl
          rw [hM32] at hs2_le_4M
          have hs_box : -11 ≤ s ∧ s ≤ 11 := by
            constructor
            · by_contra hlt; have := int_sq_ge_of_le_neg (a := 12) (by decide) (by omega : s ≤ -12); omega
            · by_contra hgt; have := int_sq_ge_of_ge (a := 12) (by decide) (by omega : 12 ≤ s); omega
          have hr2_32 : r2 ^ (5 : Nat) = 3 * (s * s) + 105 * s + 1129 := by
            change r2 ^ (5 : Nat) = M * M + (3 * s + 3) * M + 3 * (s * s) + 9 * s + 9 at hr2_eq
            rw [hM32] at hr2_eq; omega
          rw [hR4, hr2_32]
          have hlo5 : (4 - 1 : Int) ^ (5 : Nat) = 243 := by decide
          have hhi5 : (4 + 1 : Int) ^ (5 : Nat) = 3125 := by decide
          rw [hlo5, hhi5]
          have hfac_lo : 3 * (s * s) + 105 * s + 1129 - 337 = (s + 11) * (3 * s + 72) := by grind
          have hfac_hi : 2647 - (3 * (s * s) + 105 * s + 1129) = (11 - s) * (3 * s + 138) := by grind
          have hnn1 := Int.mul_nonneg (by omega : 0 ≤ s + 11) (by omega : 0 ≤ 3 * s + 72)
          have hnn2 := Int.mul_nonneg (by omega : 0 ≤ 11 - s) (by omega : 0 ≤ 3 * s + 138)
          omega
        · have hp5 : p = 5 := by omega
          subst hp5
          have hM243 : M = 243 := by dsimp [M]; rw [hM_eq, hr1_3]; decide
          have hR9 : R = 9 := by dsimp [R]; rw [hr1_3]; rfl
          rw [hM243] at hs2_le_4M
          have hs_box : -31 ≤ s ∧ s ≤ 31 := by
            constructor
            · by_contra hlt; have := int_sq_ge_of_le_neg (a := 32) (by decide) (by omega : s ≤ -32); omega
            · by_contra hgt; have := int_sq_ge_of_ge (a := 32) (by decide) (by omega : 32 ≤ s); omega
          have hr2_243 : r2 ^ (5 : Nat) = 3 * (s * s) + 738 * s + 59787 := by
            change r2 ^ (5 : Nat) = M * M + (3 * s + 3) * M + 3 * (s * s) + 9 * s + 9 at hr2_eq
            rw [hM243] at hr2_eq; omega
          rw [hR9, hr2_243]
          have hlo5 : (9 - 1 : Int) ^ (5 : Nat) = 32768 := by decide
          have hhi5 : (9 + 1 : Int) ^ (5 : Nat) = 100000 := by decide
          rw [hlo5, hhi5]
          have hfac_lo : 3 * (s * s) + 738 * s + 59787 - 39792 = (s + 31) * (3 * s + 645) := by grind
          have hfac_hi : 85548 - (3 * (s * s) + 738 * s + 59787) = (31 - s) * (3 * s + 831) := by grind
          have hnn1 := Int.mul_nonneg (by omega : 0 ≤ s + 31) (by omega : 0 ≤ 3 * s + 645)
          have hnn2 := Int.mul_nonneg (by omega : 0 ≤ 31 - s) (by omega : 0 ≤ 3 * s + 831)
          omega
      · obtain ⟨K, hK_def⟩ : ∃ K : Int, K = r1 ^ m := ⟨r1 ^ m, rfl⟩
        have hM_K : M = r1 * (K * K) := by
          dsimp [M]; rw [hK_def, hM_eq, hm_eq]
          rw [Nat.add_comm (2 * m) 1, int_pow_add, show r1 ^ (1 : Nat) = r1 from by simp [Int.pow_succ]]
          have h2m : r1 ^ (2 * m) = (r1 ^ m) * (r1 ^ m) := by
            rw [Nat.mul_comm 2 m, ← int_pow_mul_nat' r1 m 2]; simp [Int.pow_succ]
          rw [h2m]
        have ⟨h16r, hsq_hi, hsq_lo⟩ := sq_squeeze_core hm2 hr1_ge2 hsmall hK_def hM_K
        have hRp1_K4 : R ^ (p - 1) = K * K * K * K := by
          have hp1 : p - 1 = m * 2 := by omega
          dsimp [R]; rw [hK_def, hp1]
          have hsq : ∀ (x : Int) (k : Nat), (x * x) ^ k = (x ^ k) * (x ^ k) := by
            intro x k; induction k with
            | zero => simp
            | succ j ih => rw [Int.pow_succ, Int.pow_succ, ih]; grind
          rw [hsq r1 (m * 2), ← int_pow_mul_nat' r1 m 2]
          simp [Int.pow_succ]; grind
        have h16M_le_K4 : 16 * M ≤ K * K * K * K := by
          rw [hM_K]
          have := Int.mul_le_mul_of_nonneg_right h16r (int_sq_nonneg K); grind
        have h_up_gap : 4 * (K * K * K * K) ≤ (R + 1) ^ p - R ^ p - 16 * M := by
          have h5' := succ_pow_sub_ge_five (by omega : 1 ≤ R) p h5
          rw [hRp1_K4] at h5'; omega
        have h_dn_gap : 3 * (K * K * K * K) + 3 * M ≤ R ^ p - (R - 1) ^ p + 3 * M := by
          have h3' := pred_pow_sub_ge_three hR_ge4 p h5
          rw [hRp1_K4] at h3'; omega
        have h3s_sq_le : (3 * s * (M + 3)) * (3 * s * (M + 3)) ≤ 36 * M * ((M + 3) * (M + 3)) := by
          have hrew : (3 * s * (M + 3)) * (3 * s * (M + 3)) = (s * s) * (9 * ((M + 3) * (M + 3))) := by grind
          have hrew2 : 36 * M * ((M + 3) * (M + 3)) = (4 * M) * (9 * ((M + 3) * (M + 3))) := by grind
          rw [hrew, hrew2]
          exact Int.mul_le_mul_of_nonneg_right hs2_le_4M (by have := int_sq_nonneg (M + 3); omega)
        have hr2_M : r2 ^ p = R ^ p + 3 * s * (M + 3) + 3 * M + 3 * (s * s) + 9 := by
          rw [hRp_eq_M2]; dsimp [M] at hr2_eq ⊢; grind
        have hs2_nn := int_sq_nonneg s
        constructor
        · have hlin_lo : -3 * s * (M + 3) < R ^ p - (R - 1) ^ p + 3 * M := by
            by_contra hge
            have hge' : R ^ p - (R - 1) ^ p + 3 * M ≤ -3 * s * (M + 3) := by omega
            have hsq_ge : (R ^ p - (R - 1) ^ p + 3 * M) * (R ^ p - (R - 1) ^ p + 3 * M) ≤
                (-3 * s * (M + 3)) * (-3 * s * (M + 3)) :=
              Int.mul_le_mul hge' hge' (by omega) (by omega)
            have hsym : (-3 * s * (M + 3)) * (-3 * s * (M + 3)) =
                (3 * s * (M + 3)) * (3 * s * (M + 3)) := by grind
            have hgap_sq : (3 * (K * K * K * K) + 3 * M) * (3 * (K * K * K * K) + 3 * M) ≤
                (R ^ p - (R - 1) ^ p + 3 * M) * (R ^ p - (R - 1) ^ p + 3 * M) :=
              Int.mul_le_mul h_dn_gap h_dn_gap (by omega) (by omega)
            omega
          have hneg3 : -(3 * s * (M + 3)) = -3 * s * (M + 3) := by grind
          omega
        · have hlin_hi : 3 * s * (M + 3) < (R + 1) ^ p - R ^ p - 16 * M := by
            by_contra hge
            have hge' : (R + 1) ^ p - R ^ p - 16 * M ≤ 3 * s * (M + 3) := by omega
            have hsq_ge : ((R + 1) ^ p - R ^ p - 16 * M) * ((R + 1) ^ p - R ^ p - 16 * M) ≤
                (3 * s * (M + 3)) * (3 * s * (M + 3)) :=
              Int.mul_le_mul hge' hge' (by omega) (by omega)
            have hgap_sq : (4 * (K * K * K * K)) * (4 * (K * K * K * K)) ≤
                ((R + 1) ^ p - R ^ p - 16 * M) * ((R + 1) ^ p - R ^ p - 16 * M) :=
              Int.mul_le_mul h_up_gap h_up_gap (by omega) (by omega)
            omega
          omega
    by_cases hle : r2 ≤ R - 1
    · have := int_pow_ge_of_ge (by omega : 0 ≤ r2) hle p; omega
    · have hge : R + 1 ≤ r2 := by omega
      have := int_pow_ge_of_ge (by omega : 0 ≤ R + 1) hge p; omega

end EuclideanCatalan