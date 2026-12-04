import OMAStatements.S_mo_477204
import Mathlib

namespace OMA.W236

open OMA.S_mo_477204

theorem ti_bound (k : ℕ) : |totientInverse k| ≤ (k : ℤ) * k := by
  unfold totientInverse
  calc |∑ d ∈ k.divisors, ArithmeticFunction.moebius d * (d : ℤ)|
      ≤ ∑ d ∈ k.divisors, |ArithmeticFunction.moebius d * (d : ℤ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ k.divisors, (k : ℤ) := by
        apply Finset.sum_le_sum
        intro d hd
        rw [abs_mul]
        have h1 : |(ArithmeticFunction.moebius d : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
        have h2 : d ≤ k := Nat.divisor_le hd
        have h3 : |(d : ℤ)| = d := abs_of_nonneg (by positivity)
        rw [h3]
        calc |(ArithmeticFunction.moebius d : ℤ)| * (d : ℤ) ≤ 1 * (d : ℤ) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ k := by rw [one_mul]; exact_mod_cast h2
    _ = (k.divisors.card : ℤ) * k := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k : ℤ) * k := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.card_divisors_le_self k

noncomputable def S (n : ℕ) : ℤ :=
  ∑ y ∈ Finset.Icc 1 n, ∑ x ∈ Finset.Icc 1 n,
    totientInverse (Int.gcd (curvePolynomial x y) (n : ℤ))

theorem ws_eq (n : ℕ) : weightedSum n = (S n : ℚ) / n := by
  unfold weightedSum S
  push_cast
  rfl

theorem S_bound (n : ℕ) (hn : 1 ≤ n) : |S n| ≤ (n : ℤ) ^ 4 := by
  unfold S
  calc |∑ y ∈ Finset.Icc 1 n, ∑ x ∈ Finset.Icc 1 n,
        totientInverse (Int.gcd (curvePolynomial x y) (n : ℤ))|
      ≤ ∑ y ∈ Finset.Icc 1 n, |∑ x ∈ Finset.Icc 1 n,
        totientInverse (Int.gcd (curvePolynomial x y) (n : ℤ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ Finset.Icc 1 n, ∑ x ∈ Finset.Icc 1 n, ((n : ℤ) * n) := by
        apply Finset.sum_le_sum
        intro y _
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro x _
        refine (ti_bound _).trans ?_
        have hg : Int.gcd (curvePolynomial x y) (n : ℤ) ≤ n := by
          rw [Int.gcd_eq_natAbs_gcd_natAbs]
          simpa using Nat.gcd_le_right (m := (curvePolynomial x y).natAbs) (n := n) (by omega)
        have hg' : ((Int.gcd (curvePolynomial x y) (n : ℤ) : ℕ) : ℤ) ≤ n := by exact_mod_cast hg
        exact mul_le_mul hg' hg' (by positivity) (by positivity)
    _ = (n : ℤ) ^ 4 := by
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        push_cast
        ring

theorem den_le (p S : ℤ) (hS : S ≠ 0) : ((p : ℚ) / (S : ℚ)).den ≤ S.natAbs := by
  rw [← Rat.divInt_eq_div]
  have h := Rat.den_dvd p S
  have h2 : (Rat.divInt p S).den ∣ S.natAbs := by
    have := Int.natAbs_dvd_natAbs.2 h
    simpa using this
  exact Nat.le_of_dvd (Int.natAbs_pos.2 hS) h2

theorem denom_bound (n : ℕ) (hn : 1 ≤ n) : denominator n ≤ n ^ 4 := by
  unfold denominator
  split_ifs with h
  · exact Nat.one_le_pow _ _ hn
  · rw [ws_eq] at h ⊢
    have hS : S n ≠ 0 := by
      intro h0
      apply h
      simp [h0]
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have he : (etaCoeff n : ℚ) / ((S n : ℚ) / n) = ((etaCoeff n * n : ℤ) : ℚ) / (S n : ℚ) := by
      rw [div_div_eq_mul_div]
      push_cast
      rfl
    rw [he]
    refine (den_le _ _ hS).trans ?_
    have := S_bound n hn
    have h4 : ((S n).natAbs : ℤ) ≤ ((n ^ 4 : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      push_cast
      exact this
    exact_mod_cast h4

end OMA.W236

theorem OMA.solution : type_of% @OMA.S_mo_477204.main := by
  refine ⟨5, fun s hs => ?_⟩
  apply LSeriesSummable_of_le_const_mul_rpow hs
  refine ⟨1, fun n hn => ?_⟩
  have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
  have hb := OMA.W236.denom_bound n h1
  rw [Complex.norm_natCast, one_mul]
  have : ((5 : ℝ) - 1) = ((4 : ℕ) : ℝ) := by norm_num
  rw [this, Real.rpow_natCast]
  exact_mod_cast hb
