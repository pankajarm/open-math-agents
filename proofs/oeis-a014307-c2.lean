import OMAStatements.S_oeis_a014307_c2
import Mathlib

-- Part (i) is the proof on upstream main (proofs/oeis-a014307.lean, PR #34807 by Volkopat), namespaces renamed.

namespace OMA.P_oeis_a014307_c2

open OMA.S_oeis_a014307_c2

private lemma kurkovR_step (m : ℚ) (n k : ℕ) :
    kurkovR m (n + 1) (k + 2) = kurkovR m (n + 1) (k + 1) - kurkovR m n (k + 1) := by
  simp only [kurkovR, Finset.sum_range_succ]
  ring

private lemma kurkovR_one (m : ℚ) (n : ℕ) :
    kurkovR m (n + 1) 1 = m * kurkovR m (n + 1) 0 - kurkovR m n 0 := by
  simp [kurkovR]

private lemma kurkovR_diag (m : ℚ) (n : ℕ) :
    kurkovR m (n + 1) (n + 1) = (m - 1) * kurkovR m (n + 1) 0 := by
  simp only [kurkovR]
  ring

-- Key finite-difference formula - for all k >= 1 and n >= k,
-- R(n, k) = ∑_{j=0}^{k-1} (-1)^j * C(k-1, j) * (m * R(n-j, 0) - R(n-1-j, 0))!
private lemma kurkovR_diff (m : ℚ) :
    ∀ (k : ℕ) (n : ℕ), k + 1 ≤ n →
      kurkovR m n (k + 1) =
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) *
            (m * kurkovR m (n - j) 0 - kurkovR m (n - 1 - j) 0) := by
  intro k
  induction k with
  | zero =>
    intro n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [kurkovR_one]
  | succ k ih =>
    intro n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [kurkovR_step, ih (n' + 1) (by omega), ih n' (by omega)]
    -- Combine via Pascal's identity C(k+1, j) = C(k, j) + C(k, j-1)!
    let f : ℕ → ℚ := fun j => m * kurkovR m (n' + 1 - j) 0 - kurkovR m (n' - j) 0
    have h1 : ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) *
          (m * kurkovR m (n' + 1 - j) 0 - kurkovR m (n' + 1 - 1 - j) 0) =
        ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * f j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [f]
    have h2 : ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) *
          (m * kurkovR m (n' - j) 0 - kurkovR m (n' - 1 - j) 0) =
        ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * f (j + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f, show n' + 1 - (j + 1) = n' - j by omega, show n' - (j + 1) = n' - 1 - j by omega]
    have h3 : ∑ j ∈ Finset.range (k + 2), (-1 : ℚ) ^ j * (Nat.choose (k + 1) j : ℚ) *
          (m * kurkovR m (n' + 1 - j) 0 - kurkovR m (n' + 1 - 1 - j) 0) =
        ∑ j ∈ Finset.range (k + 2), (-1 : ℚ) ^ j * (Nat.choose (k + 1) j : ℚ) * f j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [f]
    rw [h1, h2, h3]
    conv_rhs => rw [Finset.sum_range_succ']
    have hsplit : ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ (j + 1) * (Nat.choose (k + 1) (j + 1) : ℚ) * f (j + 1) =
        (∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ (j + 1) * (Nat.choose k (j + 1) : ℚ) * f (j + 1)) -
        (∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * f (j + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
    rw [hsplit]
    have hshift : (∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ (j + 1) * (Nat.choose k (j + 1) : ℚ) * f (j + 1)) +
        (-1 : ℚ) ^ 0 * (Nat.choose (k + 1) 0 : ℚ) * f 0 =
        ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * f j := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero,
        mul_zero, zero_mul, add_zero]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right]
    linarith

private lemma deriv_expSeries : PowerSeries.derivative ℚ expSeries = expSeries := by
  ext n
  rw [PowerSeries.coeff_derivative]
  simp only [expSeries, PowerSeries.coeff_mk, Nat.factorial_succ, Nat.cast_mul, mul_inv]
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hn1]

private noncomputable def expNegSeries : PowerSeries ℚ :=
  PowerSeries.mk (fun k => (-1 : ℚ) ^ k / (k.factorial : ℚ))

private lemma deriv_expNegSeries : PowerSeries.derivative ℚ expNegSeries = -expNegSeries := by
  ext n
  rw [PowerSeries.coeff_derivative, map_neg]
  simp only [expNegSeries, PowerSeries.coeff_mk, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hn1]

private lemma eq_of_deriv_eq_zero (F : PowerSeries ℚ) (h0 : PowerSeries.coeff 0 F = 0)
    (hd : PowerSeries.derivative ℚ F = 0) : F = 0 := by
  ext n
  cases n with
  | zero => simp [h0]
  | succ n =>
    have hc := congr_arg (PowerSeries.coeff n) hd
    rw [PowerSeries.coeff_derivative, map_zero] at hc
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hc).resolve_right hn1

private lemma expSeries_mul_expNegSeries : expSeries * expNegSeries = 1 := by
  have hsub : expSeries * expNegSeries - 1 = 0 := by
    apply eq_of_deriv_eq_zero
    · simp [expSeries, expNegSeries, PowerSeries.coeff_zero_eq_constantCoeff]
    · rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz,
        deriv_expSeries, deriv_expNegSeries, smul_eq_mul, smul_eq_mul]
      ring
  exact sub_eq_zero.mp hsub

private theorem main_proved :
    ∀ A : PowerSeries ℚ,
      (∀ n : ℕ, PowerSeries.coeff n A = kurkovR 2 n 0 / (n.factorial : ℚ)) →
      A ^ 2 * (2 - expSeries) = expSeries := by
  intro A hA
  -- Step 1 - Prove A' = expNegSeries * (2 * A' - A) by comparing coeff n for all n >= 0!
  have hode1 : PowerSeries.derivative ℚ A = expNegSeries * (2 * PowerSeries.derivative ℚ A - A) := by
    ext n
    have hdiag := kurkovR_diag 2 n
    have hdiff := kurkovR_diff 2 n (n + 1) (le_refl _)
    rw [hdiag] at hdiff
    have hlhs : PowerSeries.coeff n (PowerSeries.derivative ℚ A) =
        kurkovR 2 (n + 1) 0 / (n.factorial : ℚ) := by
      rw [PowerSeries.coeff_derivative, hA (n + 1), Nat.factorial_succ, Nat.cast_mul]
      have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hn1]
    have hrhs : PowerSeries.coeff n (expNegSeries * (2 * PowerSeries.derivative ℚ A - A)) =
        (∑ j ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ j * (Nat.choose n j : ℚ) *
            (2 * kurkovR 2 (n + 1 - j) 0 - kurkovR 2 (n - j) 0)) / (n.factorial : ℚ) := by
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (f := fun i j => PowerSeries.coeff i expNegSeries * PowerSeries.coeff j (2 * PowerSeries.derivative ℚ A - A)),
        Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [map_sub, show (2 : PowerSeries ℚ) * PowerSeries.derivative ℚ A =
          PowerSeries.C (2 : ℚ) * PowerSeries.derivative ℚ A by
            rw [show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) from (map_ofNat PowerSeries.C 2).symm],
        PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative, hA (n - j + 1), hA (n - j)]
      simp only [expNegSeries, PowerSeries.coeff_mk]
      have hsub1 : n + 1 - j = n - j + 1 := by omega
      rw [hsub1]
      have hch : (Nat.choose n j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) = (n.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
      have hfact_nj : ((n - j + 1).factorial : ℚ) = ((n - j + 1 : ℕ) : ℚ) * ((n - j).factorial : ℚ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hne_n : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hne_j : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hne_nj : ((n - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
      have hne_nj1 : ((n - j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      rw [hfact_nj]
      have hch_div : (Nat.choose n j : ℚ) / (n.factorial : ℚ) =
          1 / ((j.factorial : ℚ) * ((n - j).factorial : ℚ)) := by
        field_simp [hne_n, hne_j, hne_nj]
        linarith
      calc (-1 : ℚ) ^ j / (j.factorial : ℚ) *
              (2 * (kurkovR 2 (n - j + 1) 0 / (((n - j + 1 : ℕ) : ℚ) * ((n - j).factorial : ℚ)) * ((n - j : ℕ) + 1 : ℚ)) -
                kurkovR 2 (n - j) 0 / ((n - j).factorial : ℚ))
          = (-1 : ℚ) ^ j * (2 * kurkovR 2 (n - j + 1) 0 - kurkovR 2 (n - j) 0) *
              (1 / ((j.factorial : ℚ) * ((n - j).factorial : ℚ))) := by
            have hcast : ((n - j + 1 : ℕ) : ℚ) = ((n - j : ℕ) : ℚ) + 1 := by push_cast; ring
            rw [hcast]
            have hne' : ((n - j : ℕ) : ℚ) + 1 ≠ 0 := by positivity
            field_simp [hne_j, hne_nj, hne']
        _ = (-1 : ℚ) ^ j * (2 * kurkovR 2 (n - j + 1) 0 - kurkovR 2 (n - j) 0) *
              ((Nat.choose n j : ℚ) / (n.factorial : ℚ)) := by rw [← hch_div]
        _ = (-1 : ℚ) ^ j * (Nat.choose n j : ℚ) * (2 * kurkovR 2 (n - j + 1) 0 - kurkovR 2 (n - j) 0) /
              (n.factorial : ℚ) := by ring
    rw [hlhs, hrhs]
    have hdiff' : kurkovR 2 (n + 1) 0 =
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ j * (Nat.choose n j : ℚ) *
            (2 * kurkovR 2 (n + 1 - j) 0 - kurkovR 2 (n - j) 0) := by
      have h21 : (2 : ℚ) - 1 = 1 := by norm_num
      rw [h21, one_mul] at hdiff
      simpa using hdiff
    rw [hdiff']
  -- Step 2 - Multiply by expSeries => (2 - expSeries) * A' = A!
  have hode2 : (2 - expSeries) * PowerSeries.derivative ℚ A = A := by
    have hmul := congr_arg (expSeries * ·) hode1
    rw [← mul_assoc, expSeries_mul_expNegSeries, one_mul] at hmul
    linear_combination -hmul
  -- Step 3 - Derivative of (A^2 * (2 - expSeries) * expNegSeries - 1) is 0!
  have hconst : A ^ 2 * (2 - expSeries) * expNegSeries - 1 = 0 := by
    apply eq_of_deriv_eq_zero
    · simp only [map_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, map_one,
        show PowerSeries.constantCoeff (2 : PowerSeries ℚ) = 2 from map_ofNat _ 2,
        show PowerSeries.constantCoeff A = 1 by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hA 0]; simp [kurkovR],
        show PowerSeries.constantCoeff expSeries = 1 by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [expSeries],
        show PowerSeries.constantCoeff expNegSeries = 1 by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [expNegSeries]]
      norm_num
    · rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz, Derivation.leibniz,
        PowerSeries.derivative_pow, map_sub, deriv_expSeries,
        deriv_expNegSeries, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hd2 : PowerSeries.derivative ℚ (2 : PowerSeries ℚ) = 0 := by
        rw [show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) from (map_ofNat PowerSeries.C 2).symm,
          PowerSeries.derivative_C]
      rw [hd2, zero_sub]
      calc A ^ 2 * (2 - expSeries) * -expNegSeries +
              expNegSeries * (A ^ 2 * -expSeries + (2 - expSeries) * ((2 : PowerSeries ℚ) * A ^ (2 - 1) * PowerSeries.derivative ℚ A))
          = expNegSeries * A * (2 * ((2 - expSeries) * PowerSeries.derivative ℚ A) - 2 * A) := by
              simp only [show 2 - 1 = 1 by rfl, pow_one]; ring
        _ = expNegSeries * A * (2 * A - 2 * A) := by rw [hode2]
        _ = 0 := by ring
  have h1 : A ^ 2 * (2 - expSeries) * expNegSeries = 1 := sub_eq_zero.mp hconst
  have h2 := congr_arg (· * expSeries) h1
  rw [mul_assoc, mul_comm expNegSeries expSeries, expSeries_mul_expNegSeries, mul_one, one_mul] at h2
  exact h2

end OMA.P_oeis_a014307_c2

namespace OMA.P_oeis_a014307_c2R

open OMA.S_oeis_a014307_c2

private lemma kurkovR_step (m : ℝ) (n k : ℕ) :
    kurkovRR m (n + 1) (k + 2) = kurkovRR m (n + 1) (k + 1) - kurkovRR m n (k + 1) := by
  simp only [kurkovRR, Finset.sum_range_succ]
  ring

private lemma kurkovR_one (m : ℝ) (n : ℕ) :
    kurkovRR m (n + 1) 1 = m * kurkovRR m (n + 1) 0 - kurkovRR m n 0 := by
  simp [kurkovRR]

private lemma kurkovR_diag (m : ℝ) (n : ℕ) :
    kurkovRR m (n + 1) (n + 1) = (m - 1) * kurkovRR m (n + 1) 0 := by
  simp only [kurkovRR]
  ring

-- Key finite-difference formula - for all k >= 1 and n >= k,
-- R(n, k) = ∑_{j=0}^{k-1} (-1)^j * C(k-1, j) * (m * R(n-j, 0) - R(n-1-j, 0))!
private lemma kurkovR_diff (m : ℝ) :
    ∀ (k : ℕ) (n : ℕ), k + 1 ≤ n →
      kurkovRR m n (k + 1) =
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
            (m * kurkovRR m (n - j) 0 - kurkovRR m (n - 1 - j) 0) := by
  intro k
  induction k with
  | zero =>
    intro n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [kurkovR_one]
  | succ k ih =>
    intro n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [kurkovR_step, ih (n' + 1) (by omega), ih n' (by omega)]
    -- Combine via Pascal's identity C(k+1, j) = C(k, j) + C(k, j-1)!
    let f : ℕ → ℝ := fun j => m * kurkovRR m (n' + 1 - j) 0 - kurkovRR m (n' - j) 0
    have h1 : ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
          (m * kurkovRR m (n' + 1 - j) 0 - kurkovRR m (n' + 1 - 1 - j) 0) =
        ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * f j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [f]
    have h2 : ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
          (m * kurkovRR m (n' - j) 0 - kurkovRR m (n' - 1 - j) 0) =
        ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * f (j + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f, show n' + 1 - (j + 1) = n' - j by omega, show n' - (j + 1) = n' - 1 - j by omega]
    have h3 : ∑ j ∈ Finset.range (k + 2), (-1 : ℝ) ^ j * (Nat.choose (k + 1) j : ℝ) *
          (m * kurkovRR m (n' + 1 - j) 0 - kurkovRR m (n' + 1 - 1 - j) 0) =
        ∑ j ∈ Finset.range (k + 2), (-1 : ℝ) ^ j * (Nat.choose (k + 1) j : ℝ) * f j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [f]
    rw [h1, h2, h3]
    conv_rhs => rw [Finset.sum_range_succ']
    have hsplit : ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (j + 1) * (Nat.choose (k + 1) (j + 1) : ℝ) * f (j + 1) =
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (j + 1) * (Nat.choose k (j + 1) : ℝ) * f (j + 1)) -
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * f (j + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
    rw [hsplit]
    have hshift : (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (j + 1) * (Nat.choose k (j + 1) : ℝ) * f (j + 1)) +
        (-1 : ℝ) ^ 0 * (Nat.choose (k + 1) 0 : ℝ) * f 0 =
        ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * f j := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero,
        mul_zero, zero_mul, add_zero]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right]
    linarith

private lemma deriv_expR : PowerSeries.derivative ℝ expR = expR := by
  ext n
  rw [PowerSeries.coeff_derivative]
  simp only [expR, PowerSeries.coeff_mk, Nat.factorial_succ, Nat.cast_mul, mul_inv]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hn1]

private noncomputable def expNegSeries : PowerSeries ℝ :=
  PowerSeries.mk (fun k => (-1 : ℝ) ^ k / (k.factorial : ℝ))

private lemma deriv_expNegSeries : PowerSeries.derivative ℝ expNegSeries = -expNegSeries := by
  ext n
  rw [PowerSeries.coeff_derivative, map_neg]
  simp only [expNegSeries, PowerSeries.coeff_mk, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hn1]

private lemma eq_of_deriv_eq_zero (F : PowerSeries ℝ) (h0 : PowerSeries.coeff 0 F = 0)
    (hd : PowerSeries.derivative ℝ F = 0) : F = 0 := by
  ext n
  cases n with
  | zero => simp [h0]
  | succ n =>
    have hc := congr_arg (PowerSeries.coeff n) hd
    rw [PowerSeries.coeff_derivative, map_zero] at hc
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hc).resolve_right hn1

private lemma expR_mul_expNegSeries : expR * expNegSeries = 1 := by
  have hsub : expR * expNegSeries - 1 = 0 := by
    apply eq_of_deriv_eq_zero
    · simp [expR, expNegSeries, PowerSeries.coeff_zero_eq_constantCoeff]
    · rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz,
        deriv_expR, deriv_expNegSeries, smul_eq_mul, smul_eq_mul]
      ring
  exact sub_eq_zero.mp hsub


private lemma coeff_egf (m : ℝ) (n : ℕ) :
    PowerSeries.coeff n (kurkovEgf m) = kurkovRR m n 0 / (n.factorial : ℝ) := by
  simp [kurkovEgf]

private lemma hode1 (m : ℝ) :
    PowerSeries.C (m - 1) * PowerSeries.derivative ℝ (kurkovEgf m) =
      expNegSeries * (PowerSeries.C m * PowerSeries.derivative ℝ (kurkovEgf m) - kurkovEgf m) := by
  set A := kurkovEgf m with hAdef
  have hA := coeff_egf m
  ext n
  have hdiag := kurkovR_diag m n
  have hdiff := kurkovR_diff m n (n + 1) (le_refl _)
  rw [hdiag] at hdiff
  have hlhs : PowerSeries.coeff n (PowerSeries.derivative ℝ A) =
      kurkovRR m (n + 1) 0 / (n.factorial : ℝ) := by
    rw [PowerSeries.coeff_derivative, hA (n + 1), Nat.factorial_succ, Nat.cast_mul]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hn1]
  have hrhs : PowerSeries.coeff n (expNegSeries * (PowerSeries.C m * PowerSeries.derivative ℝ A - A)) =
      (∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) *
          (m * kurkovRR m (n + 1 - j) 0 - kurkovRR m (n - j) 0)) / (n.factorial : ℝ) := by
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (f := fun i j => PowerSeries.coeff i expNegSeries *
          PowerSeries.coeff j (PowerSeries.C m * PowerSeries.derivative ℝ A - A)),
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative, hA (n - j + 1), hA (n - j)]
    simp only [expNegSeries, PowerSeries.coeff_mk]
    have hsub1 : n + 1 - j = n - j + 1 := by omega
    rw [hsub1]
    have hch : (Nat.choose n j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    have hfact_nj : ((n - j + 1).factorial : ℝ) = ((n - j + 1 : ℕ) : ℝ) * ((n - j).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hne_n : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hne_j : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hne_nj : ((n - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    rw [hfact_nj]
    have hch_div : (Nat.choose n j : ℝ) / (n.factorial : ℝ) =
        1 / ((j.factorial : ℝ) * ((n - j).factorial : ℝ)) := by
      field_simp [hne_n, hne_j, hne_nj]
      linarith
    have hcast : ((n - j + 1 : ℕ) : ℝ) = ((n - j : ℕ) : ℝ) + 1 := by push_cast; ring
    have hne' : ((n - j : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [hcast]
    calc (-1 : ℝ) ^ j / (j.factorial : ℝ) *
            (m * (kurkovRR m (n - j + 1) 0 / ((((n - j : ℕ) : ℝ) + 1) * ((n - j).factorial : ℝ)) * ((n - j : ℕ) + 1 : ℝ)) -
              kurkovRR m (n - j) 0 / ((n - j).factorial : ℝ))
        = (-1 : ℝ) ^ j * (m * kurkovRR m (n - j + 1) 0 - kurkovRR m (n - j) 0) *
            (1 / ((j.factorial : ℝ) * ((n - j).factorial : ℝ))) := by
          field_simp [hne_j, hne_nj, hne']
      _ = (-1 : ℝ) ^ j * (m * kurkovRR m (n - j + 1) 0 - kurkovRR m (n - j) 0) *
            ((Nat.choose n j : ℝ) / (n.factorial : ℝ)) := by rw [← hch_div]
      _ = (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) * (m * kurkovRR m (n - j + 1) 0 - kurkovRR m (n - j) 0) /
            (n.factorial : ℝ) := by ring
  simp only [Nat.add_sub_cancel] at hdiff
  rw [PowerSeries.coeff_C_mul, hlhs, hrhs, ← hdiff]
  ring

/-- The recursion gives (m - (m-1) exp) G' = G. -/
private lemma hode (m : ℝ) :
    (PowerSeries.C m - PowerSeries.C (m - 1) * expR) * PowerSeries.derivative ℝ (kurkovEgf m) =
      kurkovEgf m := by
  have h1 := hode1 m
  have hE := expR_mul_expNegSeries
  linear_combination (-expR) * h1 -
    (PowerSeries.C m * PowerSeries.derivative ℝ (kurkovEgf m) - kurkovEgf m) * hE


private noncomputable def Dser (m : ℝ) : PowerSeries ℝ :=
  PowerSeries.C m - PowerSeries.C (m - 1) * expR

private lemma hDdef (m : ℝ) : Dser m = PowerSeries.C m - PowerSeries.C (m - 1) * expR := rfl

private lemma target_eq (m : ℝ) : kurkovTarget m = expR * (Dser m)⁻¹ := rfl

private lemma cc_expR : PowerSeries.constantCoeff expR = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [expR]

private lemma cc_expNeg : PowerSeries.constantCoeff expNegSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [expNegSeries]

private lemma cc_D (m : ℝ) : PowerSeries.constantCoeff (Dser m) = 1 := by
  simp [Dser, cc_expR]

private lemma cc_egf (m : ℝ) : PowerSeries.constantCoeff (kurkovEgf m) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_egf]; simp [kurkovRR]

private lemma hDDi (m : ℝ) : Dser m * (Dser m)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [cc_D]; norm_num)

private lemma hdD (m : ℝ) :
    PowerSeries.derivative ℝ (Dser m) = -(PowerSeries.C (m - 1) * expR) := by
  rw [hDdef, map_sub, PowerSeries.derivative_C, Derivation.leibniz, PowerSeries.derivative_C,
    deriv_expR, smul_eq_mul, smul_eq_mul]
  ring

private lemma hdT (m : ℝ) :
    PowerSeries.derivative ℝ (kurkovTarget m) =
      PowerSeries.C m * expR * (Dser m)⁻¹ * (Dser m)⁻¹ := by
  rw [target_eq, Derivation.leibniz, PowerSeries.derivative_inv', deriv_expR, hdD,
    smul_eq_mul, smul_eq_mul]
  linear_combination (-((Dser m)⁻¹ * expR)) * hDDi m + ((Dser m)⁻¹ * expR * (Dser m)⁻¹) * hDdef m

private lemma hodeD (m : ℝ) :
    Dser m * PowerSeries.derivative ℝ (kurkovEgf m) = kurkovEgf m := hode m

private lemma part2 (m : ℝ) (hm : 0 < m) :
    PowerSeries.constantCoeff (kurkovEgf m) = 1 ∧
    PowerSeries.C m * PowerSeries.derivative ℝ (kurkovEgf m) * kurkovTarget m =
      kurkovEgf m * PowerSeries.derivative ℝ (kurkovTarget m) ∧
    ∀ H : PowerSeries ℝ, PowerSeries.constantCoeff H = 1 →
      PowerSeries.C m * PowerSeries.derivative ℝ H * kurkovTarget m =
        H * PowerSeries.derivative ℝ (kurkovTarget m) → H = kurkovEgf m := by
  set G := kurkovEgf m with hG
  set D := Dser m with hD
  set Di := (Dser m)⁻¹ with hDi
  have h1 := hDDi m
  have ho := hodeD m
  refine ⟨cc_egf m, ?_, ?_⟩
  · rw [hdT, target_eq]
    linear_combination (PowerSeries.C m * expR * Di ^ 2) * ho -
      (PowerSeries.C m * PowerSeries.derivative ℝ G * expR * Di) * h1
  · intro H hH0 hH
    rw [hdT, target_eq] at hH
    have h3 : (PowerSeries.C m * expR * Di) * (PowerSeries.derivative ℝ H - H * Di) = 0 := by
      linear_combination hH
    have hne : PowerSeries.C m * expR * Di ≠ 0 := by
      intro h
      have := congr_arg PowerSeries.constantCoeff h
      rw [map_mul, map_mul, hDi, PowerSeries.constantCoeff_inv, cc_D, cc_expR] at this
      simp at this
      exact hm.ne' this
    have h4 := (mul_eq_zero.mp h3).resolve_left hne
    have hHo : D * PowerSeries.derivative ℝ H = H := by
      linear_combination D * h4 + H * h1
    set Gi := G⁻¹ with hGi
    have hGGi : G * Gi = 1 := PowerSeries.mul_inv_cancel _ (by rw [cc_egf]; norm_num)
    have hdK : D * PowerSeries.derivative ℝ ((H - G) * Gi) = 0 := by
      rw [Derivation.leibniz, PowerSeries.derivative_inv', map_sub, smul_eq_mul, smul_eq_mul]
      linear_combination (-(H - G) * Gi ^ 2 - Gi) * ho + Gi * hHo - (H - G) * Gi * hGGi
    have hDne : D ≠ 0 := by
      intro h
      have := congr_arg PowerSeries.constantCoeff h
      rw [hD, cc_D] at this
      simp at this
    have hdK' := (mul_eq_zero.mp hdK).resolve_left hDne
    have hKGi : (H - G) * Gi = 0 := by
      apply eq_of_deriv_eq_zero _ _ hdK'
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      simp [hH0, hG, cc_egf]
    linear_combination G * hKGi - (H - G) * hGGi

private lemma part3 (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    kurkovEgf ((p : ℝ) / q) ^ p = kurkovTarget ((p : ℝ) / q) ^ q := by
  set m : ℝ := (p : ℝ) / q with hmdef
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  set G := kurkovEgf m with hG
  set D := Dser m with hD
  set Di := (Dser m)⁻¹ with hDi
  set E := expNegSeries with hEdef
  have h1 := hDDi m
  have ho := hodeD m
  have hE : expR * E = 1 := expR_mul_expNegSeries
  have hmq : ((q' + 1 : ℕ) : PowerSeries ℝ) * PowerSeries.C m = ((p' + 1 : ℕ) : PowerSeries ℝ) := by
    rw [← map_natCast (PowerSeries.C (R := ℝ)), ← map_mul, ← map_natCast (PowerSeries.C (R := ℝ))]
    congr 1
    rw [hmdef]
    have : ((q' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hΨd : PowerSeries.derivative ℝ (G ^ (p' + 1) * D ^ (q' + 1) * E ^ (q' + 1)) = 0 := by
    rw [Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_pow,
      PowerSeries.derivative_pow, PowerSeries.derivative_pow, deriv_expNegSeries, hD, hdD, ← hD]
    simp only [smul_eq_mul, Nat.add_sub_cancel]
    push_cast at hmq ⊢
    linear_combination ((p' + 1 : PowerSeries ℝ) * E ^ (q' + 1) * D ^ q' * G ^ p') * ho -
      ((q' + 1 : PowerSeries ℝ) * E ^ (q' + 1) * G ^ (p' + 1) * D ^ q') * hDdef m -
      (E ^ (q' + 1) * G ^ (p' + 1) * D ^ q') * hmq
  have hΨ : G ^ (p' + 1) * D ^ (q' + 1) * E ^ (q' + 1) = 1 := by
    have := eq_of_deriv_eq_zero (G ^ (p' + 1) * D ^ (q' + 1) * E ^ (q' + 1) - 1) (by
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        simp [hG, hD, hEdef, cc_egf, cc_D, cc_expNeg]) (by rw [map_sub, hΨd]; simp)
    exact sub_eq_zero.mp this
  have hEq : (expR * E) ^ (q' + 1) = 1 := by rw [hE, one_pow]
  have hDq : (D * Di) ^ (q' + 1) = 1 := by rw [h1, one_pow]
  rw [target_eq]
  linear_combination (expR ^ (q' + 1) * Di ^ (q' + 1)) * hΨ - G ^ (p' + 1) * hEq -
    G ^ (p' + 1) * (expR * E) ^ (q' + 1) * hDq

end OMA.P_oeis_a014307_c2R

theorem OMA.solution : type_of% @OMA.S_oeis_a014307_c2.main :=
  ⟨OMA.P_oeis_a014307_c2.main_proved, OMA.P_oeis_a014307_c2R.part2,
    OMA.P_oeis_a014307_c2R.part3⟩
