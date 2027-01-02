import OMAStatements.S_oeis_a167638_c2
import Mathlib
open Polynomial (aeval_C aeval_X coeff_X_mul coeff_sub)
open Nat (cast_mul cast_one cast_sub choose_eq_zero_of_lt choose_self factorial factorial_succ)
open Finset (Icc mem_Icc mem_coe mem_filter mem_product mem_range mem_sigma range sum_congr sum_empty sum_eq_zero sum_mul sum_nbij sum_range_succ' sum_sigma' sum_subset)

namespace OMA.S_oeis_a167638_c2

open PowerSeries BigOperators

/-! ### Part 1: Legendre-Delannoy Polynomials and 3-Term Recurrence in `ℚ[T]` -/

private noncomputable def legPoly (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ range (n + 1), Polynomial.C ((Nat.choose n k : ℚ) ^ 2) * Polynomial.X ^ k

private lemma coeff_legPoly (n k : ℕ) :
    (legPoly n).coeff k = (Nat.choose n k : ℚ) ^ 2 := by
  simp only [legPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hne; simp [hne.symm]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  · rw [choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_pow (by norm_num)]
    refine sum_eq_zero fun b hb => ?_
    have hbn : b ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hb)
    simp [show k ≠ b by omega]

private lemma legPoly_recurrence (n : ℕ) (hn : 1 ≤ n) :
    Polynomial.C ((n + 1 : ℕ) : ℚ) * legPoly (n + 1) =
      Polynomial.C ((2 * n + 1 : ℕ) : ℚ) * (1 + Polynomial.X) * legPoly n -
      Polynomial.C (n : ℚ) * (1 - Polynomial.X) ^ 2 * legPoly (n - 1) := by
  ext k
  have h1X : (1 + Polynomial.X : Polynomial ℚ) * legPoly n =
      legPoly n + Polynomial.X * legPoly n := by ring
  have hsq : (1 - Polynomial.X : Polynomial ℚ) ^ 2 * legPoly (n - 1) =
      legPoly (n - 1) - Polynomial.C 2 * (Polynomial.X * legPoly (n - 1)) +
        Polynomial.X ^ 2 * legPoly (n - 1) := by
    simp only [map_ofNat]; ring
  rw [Polynomial.coeff_C_mul, coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
      mul_assoc, Polynomial.coeff_C_mul, h1X, hsq,
      Polynomial.coeff_add, Polynomial.coeff_add, coeff_sub, Polynomial.coeff_C_mul]
  cases k with
  | zero =>
      simp only [Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_pow_mul', show ¬ 2 ≤ 0 by omega,
        ↓reduceIte, coeff_legPoly, Nat.choose_zero_right, cast_one, one_pow]
      push_cast; ring
  | succ k =>
      cases k with
      | zero =>
          simp only [coeff_X_mul, Polynomial.coeff_X_pow_mul', show ¬ 2 ≤ 1 by omega,
            ↓reduceIte, coeff_legPoly, zero_add, Nat.choose_one_right, Nat.choose_zero_right, cast_one, one_pow]
          have hnm : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
            rw [cast_sub hn, cast_one]
          rw [hnm]; push_cast; ring
      | succ j =>
          simp only [coeff_X_mul, Polynomial.coeff_X_pow_mul', show 2 ≤ j + 2 by omega,
            ↓reduceIte, show j + 2 - 2 = j by omega, coeff_legPoly]
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
          by_cases hgt : m + 2 < j + 2
          · rw [choose_eq_zero_of_lt (by omega : m + 2 < j + 2),
                choose_eq_zero_of_lt (by omega : m + 1 < j + 2),
                choose_eq_zero_of_lt (by omega : m + 1 < j + 1),
                choose_eq_zero_of_lt (by omega : m < j + 2),
                choose_eq_zero_of_lt (by omega : m < j + 1),
                choose_eq_zero_of_lt (by omega : m < j)]
            push_cast; ring
          · by_cases heq1 : j + 2 = m + 2
            · have hjm : m = j := by omega
              rw [hjm]
              rw [choose_self, choose_eq_zero_of_lt (by omega : j + 1 < j + 2),
                  choose_self, choose_eq_zero_of_lt (by omega : j < j + 2),
                  choose_eq_zero_of_lt (by omega : j < j + 1), choose_self]
              push_cast; ring
            · by_cases heq2 : j + 2 = m + 1
              · have hjm : m = j + 1 := by omega
                subst hjm
                have h1 : Nat.choose (j + 3) (j + 2) = j + 3 := Nat.choose_succ_self_right (j + 2)
                have h2 : Nat.choose (j + 2) (j + 1) = j + 2 := Nat.choose_succ_self_right (j + 1)
                have h3 : Nat.choose (j + 1) j = j + 1 := Nat.choose_succ_self_right j
                rw [show j + 1 + 1 + 1 = j + 3 by omega, show j + 1 + 1 = j + 2 by omega,
                    h1, choose_self, h2, choose_eq_zero_of_lt (by omega : j + 1 < j + 2),
                    choose_self, h3]
                push_cast; ring
              · -- General case: `j + 2 ≤ m`!
                have hjm : j + 2 ≤ m := by omega
                set D : ℚ := ((factorial (j + 2) : ℕ) : ℚ) * ((factorial (m - j) : ℕ) : ℚ)
                have hD0 : D ≠ 0 := mul_ne_zero
                  (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
                  (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
                have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD0
                apply mul_left_cancel₀ hD2
                -- Express `D * C(...)` in terms of `m!` for all 6 binomial coefficients!
                have hc1 : D * (Nat.choose (m + 2) (j + 2) : ℚ) =
                    ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by
                  have h := Nat.choose_mul_factorial_mul_factorial (show j + 2 ≤ m + 2 by omega)
                  have hsub : m + 2 - (j + 2) = m - j := by omega
                  rw [hsub] at h
                  have hq : (Nat.choose (m + 2) (j + 2) : ℚ) * D = ((factorial (m + 2) : ℕ) : ℚ) := by
                    simpa [D, mul_assoc] using (show ((Nat.choose (m + 2) (j + 2) * factorial (j + 2) * factorial (m - j) : ℕ) : ℚ) =
                      ((factorial (m + 2) : ℕ) : ℚ) by exact_mod_cast h)
                  rw [mul_comm, hq, factorial_succ, factorial_succ]
                  push_cast; ring
                have hc2 : D * (Nat.choose (m + 1) (j + 2) : ℚ) =
                    ((m + 1 : ℕ) : ℚ) * ((m - j : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by
                  have h := Nat.choose_mul_factorial_mul_factorial (show j + 2 ≤ m + 1 by omega)
                  have hsub : m + 1 - (j + 2) = m - j - 1 := by omega
                  have hf : factorial (m - j) = (m - j) * factorial (m - j - 1) := by
                    rw [show m - j = (m - j - 1) + 1 by omega, factorial_succ, show m - j - 1 + 1 = m - j by omega]
                  rw [hsub] at h
                  have hq : (Nat.choose (m + 1) (j + 2) : ℚ) * ((factorial (j + 2) : ℕ) : ℚ) *
                      ((factorial (m - j - 1) : ℕ) : ℚ) = ((factorial (m + 1) : ℕ) : ℚ) :=
                    mod_cast h
                  calc D * (Nat.choose (m + 1) (j + 2) : ℚ)
                    _ = ((m - j : ℕ) : ℚ) * ((Nat.choose (m + 1) (j + 2) : ℚ) *
                          ((factorial (j + 2) : ℕ) : ℚ) * ((factorial (m - j - 1) : ℕ) : ℚ)) := by
                          simp only [D, hf, cast_mul]; ring
                    _ = ((m - j : ℕ) : ℚ) * ((factorial (m + 1) : ℕ) : ℚ) := by rw [hq]
                    _ = ((m + 1 : ℕ) : ℚ) * ((m - j : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by
                          rw [factorial_succ]; push_cast; ring
                have hc3 : D * (Nat.choose (m + 1) (j + 1) : ℚ) =
                    ((j + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by
                  have h := Nat.choose_mul_factorial_mul_factorial (show j + 1 ≤ m + 1 by omega)
                  have hsub : m + 1 - (j + 1) = m - j := by omega
                  rw [hsub] at h
                  have hq : (Nat.choose (m + 1) (j + 1) : ℚ) * ((factorial (j + 1) : ℕ) : ℚ) *
                      ((factorial (m - j) : ℕ) : ℚ) = ((factorial (m + 1) : ℕ) : ℚ) :=
                    mod_cast h
                  calc D * (Nat.choose (m + 1) (j + 1) : ℚ)
                    _ = ((j + 2 : ℕ) : ℚ) * ((Nat.choose (m + 1) (j + 1) : ℚ) *
                          ((factorial (j + 1) : ℕ) : ℚ) * ((factorial (m - j) : ℕ) : ℚ)) := by
                          simp only [D, factorial_succ (j + 1), cast_mul]; ring
                    _ = ((j + 2 : ℕ) : ℚ) * ((factorial (m + 1) : ℕ) : ℚ) := by rw [hq]
                    _ = ((j + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by
                          rw [factorial_succ]; push_cast; ring
                have hc4 : D * (Nat.choose m (j + 2) : ℚ) =
                    ((m - j : ℕ) : ℚ) * ((m - j - 1 : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by
                  have h := Nat.choose_mul_factorial_mul_factorial hjm
                  have hsub : m - (j + 2) = m - j - 2 := by omega
                  have hf : factorial (m - j) = (m - j) * ((m - j - 1) * factorial (m - j - 2)) := by
                    have h1 : m - j = (m - j - 1) + 1 := by omega
                    have h2 : m - j - 1 = (m - j - 2) + 1 := by omega
                    conv_lhs => rw [h1, factorial_succ, ← h1]
                    conv_lhs => rw [h2, factorial_succ, ← h2]
                  rw [hsub] at h
                  have hq : (Nat.choose m (j + 2) : ℚ) * ((factorial (j + 2) : ℕ) : ℚ) *
                      ((factorial (m - j - 2) : ℕ) : ℚ) = ((factorial m : ℕ) : ℚ) :=
                    mod_cast h
                  calc D * (Nat.choose m (j + 2) : ℚ)
                    _ = ((m - j : ℕ) : ℚ) * ((m - j - 1 : ℕ) : ℚ) * ((Nat.choose m (j + 2) : ℚ) *
                          ((factorial (j + 2) : ℕ) : ℚ) * ((factorial (m - j - 2) : ℕ) : ℚ)) := by
                          simp only [D, hf, cast_mul]; ring
                    _ = ((m - j : ℕ) : ℚ) * ((m - j - 1 : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by rw [hq]
                have hc5 : D * (Nat.choose m (j + 1) : ℚ) =
                    ((j + 2 : ℕ) : ℚ) * ((m - j : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by
                  have h := Nat.choose_mul_factorial_mul_factorial (show j + 1 ≤ m by omega)
                  have hsub : m - (j + 1) = m - j - 1 := by omega
                  have hf : factorial (m - j) = (m - j) * factorial (m - j - 1) := by
                    rw [show m - j = (m - j - 1) + 1 by omega, factorial_succ, show m - j - 1 + 1 = m - j by omega]
                  rw [hsub] at h
                  have hq : (Nat.choose m (j + 1) : ℚ) * ((factorial (j + 1) : ℕ) : ℚ) *
                      ((factorial (m - j - 1) : ℕ) : ℚ) = ((factorial m : ℕ) : ℚ) :=
                    mod_cast h
                  calc D * (Nat.choose m (j + 1) : ℚ)
                    _ = ((j + 2 : ℕ) : ℚ) * ((m - j : ℕ) : ℚ) * ((Nat.choose m (j + 1) : ℚ) *
                          ((factorial (j + 1) : ℕ) : ℚ) * ((factorial (m - j - 1) : ℕ) : ℚ)) := by
                          simp only [D, factorial_succ (j + 1), hf, cast_mul]; ring
                    _ = ((j + 2 : ℕ) : ℚ) * ((m - j : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by rw [hq]
                have hc6 : D * (Nat.choose m j : ℚ) =
                    ((j + 2 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by
                  have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ m by omega)
                  have hq : (Nat.choose m j : ℚ) * ((factorial j : ℕ) : ℚ) *
                      ((factorial (m - j) : ℕ) : ℚ) = ((factorial m : ℕ) : ℚ) :=
                    mod_cast h
                  calc D * (Nat.choose m j : ℚ)
                    _ = ((j + 2 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) * ((Nat.choose m j : ℚ) *
                          ((factorial j : ℕ) : ℚ) * ((factorial (m - j) : ℕ) : ℚ)) := by
                          simp only [D, factorial_succ (j + 1), factorial_succ j, cast_mul]; ring
                    _ = ((j + 2 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by rw [hq]
                have hmj : ((m - j : ℕ) : ℚ) = (m : ℚ) - (j : ℚ) := by rw [cast_sub (by omega)]
                have hmj1 : ((m - j - 1 : ℕ) : ℚ) = (m : ℚ) - (j : ℚ) - 1 := by
                  rw [cast_sub (by omega), hmj, cast_one]
                rw [show m + 1 + 1 = m + 2 by omega]
                have hL : D ^ 2 * (((m + 2 : ℕ) : ℚ) * (Nat.choose (m + 2) (j + 2) : ℚ) ^ 2) =
                    ((m + 2 : ℕ) : ℚ) * (D * (Nat.choose (m + 2) (j + 2) : ℚ)) ^ 2 := by ring
                have hR : D ^ 2 * (((2 * (m + 1) + 1 : ℕ) : ℚ) *
                      ((Nat.choose (m + 1) (j + 2) : ℚ) ^ 2 + (Nat.choose (m + 1) (j + 1) : ℚ) ^ 2) -
                      ((m + 1 : ℕ) : ℚ) * ((Nat.choose m (j + 2) : ℚ) ^ 2 -
                        2 * (Nat.choose m (j + 1) : ℚ) ^ 2 + (Nat.choose m j : ℚ) ^ 2)) =
                    ((2 * (m + 1) + 1 : ℕ) : ℚ) *
                      ((D * (Nat.choose (m + 1) (j + 2) : ℚ)) ^ 2 + (D * (Nat.choose (m + 1) (j + 1) : ℚ)) ^ 2) -
                    ((m + 1 : ℕ) : ℚ) * ((D * (Nat.choose m (j + 2) : ℚ)) ^ 2 -
                      2 * (D * (Nat.choose m (j + 1) : ℚ)) ^ 2 + (D * (Nat.choose m j : ℚ)) ^ 2) := by ring
                rw [hL, hR, hc1, hc2, hc3, hc4, hc5, hc6, hmj1, hmj]
                push_cast; ring

/-! ### Part 2: Algebraic Identity in `PowerSeries (Polynomial ℚ)` -/

private lemma eq_of_derivative_eq_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (f : PowerSeries R) (hf0 : coeff 0 f = 0) (hd : derivative R f = 0) :
    f = 0 := by
  apply ext; intro n
  cases n with
  | zero => simpa using hf0
  | succ n =>
      have h := congrArg (coeff n) hd
      rw [coeff_derivative, map_zero] at h
      have hne : ((n : R) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact (mul_eq_zero.mp h).resolve_right hne

private noncomputable def Pseries : PowerSeries (Polynomial ℚ) :=
  mk legPoly

private noncomputable def Dpoly : PowerSeries (Polynomial ℚ) :=
  1 - C (Polynomial.C 2 * (1 + Polynomial.X)) * X +
    C ((1 - Polynomial.X) ^ 2) * X ^ 2

private lemma ps_deriv_mul (f g : PowerSeries (Polynomial ℚ)) :
    derivative (Polynomial ℚ) (f * g) =
      f * derivative (Polynomial ℚ) g + g * derivative (Polynomial ℚ) f := by
  simp [Derivation.leibniz]

private lemma ps_deriv_pow (f : PowerSeries (Polynomial ℚ)) (k : ℕ) :
    derivative (Polynomial ℚ) (f ^ k) =
      (k : PowerSeries (Polynomial ℚ)) * f ^ (k - 1) * derivative (Polynomial ℚ) f := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ps_deriv_mul, ih]
      cases k with
      | zero => simp
      | succ k =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, cast_one, pow_succ]
          ring

private lemma Dpoly_mul_Pseries_sq : Dpoly * Pseries ^ 2 = 1 := by
  -- First prove `Dpoly * Pseries' = (C (1 + T) - C ((1 - T)^2) * Y) * Pseries`!
  have hode : Dpoly * derivative (Polynomial ℚ) Pseries =
      (C (1 + Polynomial.X) - C ((1 - Polynomial.X) ^ 2) * X) * Pseries := by
    apply ext; intro n
    rw [Dpoly, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, sub_mul, mul_assoc,
        map_add, map_sub, map_sub, coeff_C_mul, coeff_C_mul,
        coeff_C_mul, coeff_C_mul, coeff_derivative]
    cases n with
    | zero =>
        rw [coeff_zero_X_mul, coeff_zero_X_mul, coeff_X_pow_mul']
        simp only [show ¬ 2 ≤ 0 by omega, ↓reduceIte, mul_zero, sub_zero, add_zero,
          Pseries, coeff_mk, legPoly, Finset.sum_range_succ, Finset.range_zero,
          sum_empty, zero_add, choose_self, Nat.choose_zero_right,
          cast_one, one_pow, pow_zero, pow_one, mul_one, map_one]
        ring
    | succ n =>
        rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_X_pow_mul']
        cases n with
        | zero =>
            simp only [show ¬ 2 ≤ 1 by omega, ↓reduceIte, mul_zero, add_zero,
              coeff_derivative, Pseries, coeff_mk]
            have hrec := legPoly_recurrence 1 (by omega)
            simp only [Nat.sub_self] at hrec
            have hleg0 : legPoly 0 = 1 := by simp [legPoly]
            have hleg1 : legPoly 1 = 1 + Polynomial.X := by
              simp [legPoly, Finset.sum_range_succ]
            rw [hleg1, hleg0] at hrec
            have h2 : Polynomial.C ((1 + 1 : ℕ) : ℚ) = 2 := by rw [map_natCast]; norm_num
            have h3 : Polynomial.C ((2 * 1 + 1 : ℕ) : ℚ) = 3 := by rw [map_natCast]; norm_num
            have h1 : Polynomial.C ((1 : ℕ) : ℚ) = 1 := by simp
            have hc2 : Polynomial.C (2 : ℚ) = 2 := by rw [map_ofNat]
            rw [h2, h3, h1] at hrec
            rw [hleg1, hleg0, hc2]
            push_cast
            linear_combination hrec
        | succ m =>
            simp only [show 2 ≤ m + 2 by omega, ↓reduceIte, show m + 2 - 2 = m by omega,
              coeff_derivative, Pseries, coeff_mk]
            have hrec := legPoly_recurrence (m + 2) (by omega)
            simp only [show m + 2 - 1 = m + 1 by omega] at hrec
            have hc1 : Polynomial.C (((m + 2) + 1 : ℕ) : ℚ) = ((m + 3 : ℕ) : Polynomial ℚ) := by
              rw [map_natCast]
            have hc2 : Polynomial.C ((2 * (m + 2) + 1 : ℕ) : ℚ) = ((2 * m + 5 : ℕ) : Polynomial ℚ) := by
              rw [map_natCast]; congr 1
            have hc3 : Polynomial.C ((m + 2 : ℕ) : ℚ) = ((m + 2 : ℕ) : Polynomial ℚ) := by
              rw [map_natCast]
            rw [hc1, hc2, hc3] at hrec
            have hc2' : Polynomial.C (2 : ℚ) = 2 := by rw [map_ofNat]
            rw [hc2']
            push_cast at hrec ⊢
            linear_combination hrec
  have hd1 : derivative (Polynomial ℚ) (1 : PowerSeries (Polynomial ℚ)) = 0 := by
    simp
  have hdD : derivative (Polynomial ℚ) Dpoly =
      -C (Polynomial.C 2) *
        (C (1 + Polynomial.X) - C ((1 - Polynomial.X) ^ 2) * X) := by
    simp only [Dpoly, map_add, map_sub, hd1, ps_deriv_mul,
      derivative_C, derivative_X, ps_deriv_pow,
      mul_one, mul_zero, add_zero, zero_sub, Nat.reduceSub, pow_one]
    have h2 : ((2 : ℕ) : PowerSeries (Polynomial ℚ)) = C (Polynomial.C 2) := by
      rw [← map_natCast C, ← map_natCast Polynomial.C]
      norm_num
    rw [h2, map_mul C, map_add C, map_one]
    ring
  have hd0 : derivative (Polynomial ℚ) (Dpoly * Pseries ^ 2 - 1) = 0 := by
    have hdp : derivative (Polynomial ℚ) (Pseries ^ 2) =
        C (Polynomial.C 2) * Pseries * derivative (Polynomial ℚ) Pseries := by
      rw [sq, ps_deriv_mul]
      have h2 : (2 : PowerSeries (Polynomial ℚ)) = C (Polynomial.C 2) := by
        rw [show (2 : PowerSeries (Polynomial ℚ)) = ((2 : ℕ) : PowerSeries (Polynomial ℚ)) by norm_num,
            ← map_natCast C, ← map_natCast Polynomial.C]; norm_num
      rw [← h2]; ring
    rw [map_sub, hd1, sub_zero, ps_deriv_mul, hdp, hdD]
    linear_combination C (Polynomial.C 2) * Pseries * hode
  have h0 : coeff 0 (Dpoly * Pseries ^ 2 - 1) = 0 := by
    rw [map_sub, coeff_zero_eq_constantCoeff, map_mul, map_pow, map_one]
    have hD0 : constantCoeff Dpoly = 1 := by
      simp [Dpoly, map_add, map_sub, map_mul, map_pow, constantCoeff_X]
    have hP0 : constantCoeff Pseries = 1 := by
      rw [← coeff_zero_eq_constantCoeff]
      simp [Pseries, legPoly]
    rw [hD0, hP0]; ring
  exact sub_eq_zero.mp (eq_of_derivative_eq_zero _ h0 hd0)

/-! ### Part 3: Substitution Homomorphism `T ↦ 1 + X`, `Y ↦ X^2` and Exponential Matching -/

private noncomputable abbrev evalPoly (p : Polynomial ℚ) : PowerSeries ℚ :=
  Polynomial.aeval (1 + X) p

private noncomputable def evalSub (F : PowerSeries (Polynomial ℚ)) : PowerSeries ℚ :=
  mk fun m =>
    ∑ n ∈ range (m / 2 + 1), coeff (m - 2 * n) (evalPoly (coeff n F))

private lemma coeff_evalSub (F : PowerSeries (Polynomial ℚ)) (m : ℕ) :
    coeff m (evalSub F) =
      ∑ n ∈ range (m / 2 + 1), coeff (m - 2 * n) (evalPoly (coeff n F)) := by
  simp [evalSub]

private lemma evalSub_add (F G : PowerSeries (Polynomial ℚ)) :
    evalSub (F + G) = evalSub F + evalSub G := by
  apply ext; intro m
  simp only [map_add, coeff_evalSub, evalPoly, Finset.sum_add_distrib]

private lemma evalSub_sub (F G : PowerSeries (Polynomial ℚ)) :
    evalSub (F - G) = evalSub F - evalSub G := by
  apply ext; intro m
  simp only [map_sub, coeff_evalSub, evalPoly, Finset.sum_sub_distrib]

private lemma evalSub_one : evalSub 1 = 1 := by
  apply ext; intro m
  rw [coeff_evalSub, PowerSeries.coeff_one, sum_range_succ']
  have hrest : ∑ n ∈ range (m / 2),
      coeff (m - 2 * (n + 1)) (evalPoly (coeff (n + 1) 1)) = 0 := by
    refine sum_eq_zero fun n _ => ?_
    rw [PowerSeries.coeff_one, if_neg (by omega)]; simp [evalPoly]
  rw [hrest, zero_add, PowerSeries.coeff_one, if_pos rfl, mul_zero, Nat.sub_zero]
  simp [evalPoly, PowerSeries.coeff_one]

private lemma evalSub_C (p : Polynomial ℚ) : evalSub (C p) = evalPoly p := by
  apply ext; intro m
  rw [coeff_evalSub, sum_range_succ']
  have hrest : ∑ n ∈ range (m / 2),
      coeff (m - 2 * (n + 1)) (evalPoly (coeff (n + 1) (C p))) = 0 := by
    refine sum_eq_zero fun n _ => ?_
    rw [coeff_C, if_neg (by omega)]; simp [evalPoly]
  rw [hrest, zero_add, coeff_zero_C, mul_zero, Nat.sub_zero]

private lemma evalSub_X : evalSub X = X ^ 2 := by
  apply ext; intro m
  rw [coeff_evalSub, coeff_X_pow]
  by_cases hm : 2 ≤ m
  · rw [Finset.sum_eq_single 1]
    · simp only [coeff_one_X, evalPoly, map_one, mul_one, PowerSeries.coeff_one]
      by_cases hm2 : m = 2
      · subst hm2; simp
      · rw [if_neg (by omega), if_neg (by omega)]
    · intro n _ hne
      rw [coeff_X, if_neg hne]; simp [evalPoly]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  · rw [if_neg (by omega)]
    refine sum_eq_zero fun n hn => ?_
    have hn0 : n = 0 := by have := mem_range.mp hn; omega
    subst hn0; simp [evalPoly]

private lemma evalSub_mul (F G : PowerSeries (Polynomial ℚ)) :
    evalSub (F * G) = evalSub F * evalSub G := by
  apply ext; intro m
  rw [coeff_evalSub, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (evalSub F) * coeff b (evalSub G))]
  -- Expand both sides as double sums over `(n1, n2)` and `(i, j)` with `2*(n1+n2) + i + j = m`!
  have hL : ∑ n ∈ range (m / 2 + 1),
      coeff (m - 2 * n) (evalPoly (coeff n (F * G))) =
      ∑ p ∈ (range (m / 2 + 1)).sigma (fun n => range (n + 1)),
        ∑ i ∈ range (m - 2 * p.1 + 1),
          coeff i (evalPoly (coeff p.2 F)) *
            coeff (m - 2 * p.1 - i) (evalPoly (coeff (p.1 - p.2) G)) := by
    rw [← sum_sigma' (range (m / 2 + 1)) (fun n => range (n + 1))
      (fun n n1 => ∑ i ∈ range (m - 2 * n + 1),
        coeff i (evalPoly (coeff n1 F)) *
          coeff (m - 2 * n - i) (evalPoly (coeff (n - n1) G)))]
    refine sum_congr rfl fun n _ => ?_
    rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a F * coeff b G)]
    dsimp only [evalPoly]
    rw [map_sum, map_sum]
    refine sum_congr rfl fun n1 _ => ?_
    rw [map_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i (evalPoly (coeff n1 F)) *
            coeff j (evalPoly (coeff (n - n1) G)))]
  let S : Finset (ℕ × ℕ × ℕ) :=
    ((range (m / 2 + 1)) ×ˢ ((range (m / 2 + 1)) ×ˢ (range (m + 1)))).filter
      (fun t => 2 * t.1 + 2 * t.2.1 + t.2.2 ≤ m)
  let term (t : ℕ × ℕ × ℕ) : ℚ :=
    coeff t.2.2 (evalPoly (coeff t.1 F)) *
      coeff (m - 2 * t.1 - 2 * t.2.1 - t.2.2) (evalPoly (coeff t.2.1 G))
  have hLHS_eq : ∑ n ∈ range (m / 2 + 1),
      coeff (m - 2 * n) (evalPoly (coeff n (F * G))) = ∑ t ∈ S, term t := by
    have hL2 : ∑ p ∈ (range (m / 2 + 1)).sigma (fun n => range (n + 1)),
        ∑ i ∈ range (m - 2 * p.1 + 1),
          coeff i (evalPoly (coeff p.2 F)) *
            coeff (m - 2 * p.1 - i) (evalPoly (coeff (p.1 - p.2) G)) =
        ∑ x ∈ ((range (m / 2 + 1)).sigma (fun n => range (n + 1))).sigma
            (fun p => range (m - 2 * p.1 + 1)),
          coeff x.2 (evalPoly (coeff x.1.2 F)) *
            coeff (m - 2 * x.1.1 - x.2) (evalPoly (coeff (x.1.1 - x.1.2) G)) :=
      sum_sigma' _ _ _
    rw [hL, hL2]
    refine sum_nbij (fun x => (x.1.2, x.1.1 - x.1.2, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_sigma, mem_range] at hx
      simp only [S, mem_filter, mem_product, mem_range]
      refine ⟨⟨by omega, by omega, by omega⟩, by omega⟩
    · intro x hx y hy hxy
      simp only [mem_coe, mem_sigma, mem_range] at hx hy
      have h1 : x.1.2 = y.1.2 := congrArg Prod.fst hxy
      have h2 : x.1.1 - x.1.2 = y.1.1 - y.1.2 := congrArg (fun p => p.2.1) hxy
      have h3 : x.2 = y.2 := congrArg (fun p => p.2.2) hxy
      have h11 : x.1.1 = y.1.1 := by omega
      exact Sigma.ext (Sigma.ext h11 (heq_of_eq h1)) (heq_of_eq h3)
    · intro t ht
      simp only [S, mem_coe, mem_filter, mem_product, mem_range] at ht
      refine ⟨⟨⟨t.1 + t.2.1, t.1⟩, t.2.2⟩, ?_, ?_⟩
      · simp only [mem_coe, mem_sigma, mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · refine Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
    · intro x hx
      simp only [mem_sigma, mem_range] at hx
      simp only [term]
      congr 2; congr 1; omega
  have hRHS_eq : ∑ a ∈ range (m + 1),
      coeff a (evalSub F) * coeff (m - a) (evalSub G) = ∑ t ∈ S, term t := by
    have hR : ∑ a ∈ range (m + 1),
        coeff a (evalSub F) * coeff (m - a) (evalSub G) =
        ∑ x ∈ ((range (m + 1)).sigma (fun a => range (a / 2 + 1))).sigma
            (fun y => range ((m - y.1) / 2 + 1)),
          coeff (x.1.1 - 2 * x.1.2) (evalPoly (coeff x.1.2 F)) *
            coeff (m - x.1.1 - 2 * x.2) (evalPoly (coeff x.2 G)) := by
      have hR1 : ∑ a ∈ range (m + 1),
          coeff a (evalSub F) * coeff (m - a) (evalSub G) =
          ∑ a ∈ range (m + 1), ∑ n1 ∈ range (a / 2 + 1), ∑ n2 ∈ range ((m - a) / 2 + 1),
            coeff (a - 2 * n1) (evalPoly (coeff n1 F)) *
              coeff (m - a - 2 * n2) (evalPoly (coeff n2 G)) := by
        refine sum_congr rfl fun a _ => ?_
        rw [coeff_evalSub, coeff_evalSub, sum_mul]
        refine sum_congr rfl fun n1 _ => ?_
        rw [Finset.mul_sum]
      rw [hR1]
      rw [sum_sigma' (range (m + 1)) (fun a => range (a / 2 + 1))
        (fun a n1 => ∑ n2 ∈ range ((m - a) / 2 + 1),
          coeff (a - 2 * n1) (evalPoly (coeff n1 F)) *
            coeff (m - a - 2 * n2) (evalPoly (coeff n2 G)))]
      exact sum_sigma' _ _ _
    rw [hR]
    refine sum_nbij (fun x => (x.1.2, x.2, x.1.1 - 2 * x.1.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_sigma, mem_range] at hx
      simp only [S, mem_filter, mem_product, mem_range]
      refine ⟨⟨by omega, by omega, by omega⟩, by omega⟩
    · intro x hx y hy hxy
      simp only [mem_coe, mem_sigma, mem_range] at hx hy
      have h1 : x.1.2 = y.1.2 := congrArg Prod.fst hxy
      have h2 : x.2 = y.2 := congrArg (fun p => p.2.1) hxy
      have h3 : x.1.1 - 2 * x.1.2 = y.1.1 - 2 * y.1.2 := congrArg (fun p => p.2.2) hxy
      have h11 : x.1.1 = y.1.1 := by omega
      exact Sigma.ext (Sigma.ext h11 (heq_of_eq h1)) (heq_of_eq h2)
    · intro t ht
      simp only [S, mem_coe, mem_filter, mem_product, mem_range] at ht
      refine ⟨⟨⟨2 * t.1 + t.2.2, t.1⟩, t.2.1⟩, ?_, ?_⟩
      · simp only [mem_coe, mem_sigma, mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · refine Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
    · intro x hx
      simp only [mem_sigma, mem_range] at hx
      simp only [term]
      congr 2; congr 1; omega
  rw [hLHS_eq, hRHS_eq]

private lemma evalSub_pow (F : PowerSeries (Polynomial ℚ)) (k : ℕ) :
    evalSub (F ^ k) = (evalSub F) ^ k := by
  induction k with
  | zero => simp [evalSub_one]
  | succ k ih => rw [pow_succ, pow_succ, evalSub_mul, ih]

private lemma evalSub_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries (Polynomial ℚ)) :
    evalSub (∑ i ∈ s, f i) = ∑ i ∈ s, evalSub (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [sum_empty]
      apply ext; intro m; simp [coeff_evalSub]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha, evalSub_add, ih]

private lemma evalPoly_legPoly (n : ℕ) : evalPoly (legPoly n) = gPoly n := by
  simp only [evalPoly, legPoly, gPoly, map_sum, map_mul, map_pow, aeval_C, aeval_X]
  refine sum_congr rfl fun k _ => ?_
  rfl

/-! ### Part 4: Constructing `E_poly = Q⁻¹ = exp(L_poly)` and Finishing A167638 -/

private noncomputable def Lpoly : PowerSeries (Polynomial ℚ) :=
  mk fun n => if n = 0 then 0 else Polynomial.C ((1 : ℚ) / (n : ℚ)) * legPoly n

private lemma evalSub_Lpoly : evalSub Lpoly = balaLog := by
  apply ext; intro m
  rw [coeff_evalSub, balaLog, coeff_mk, balaLogTrunc, map_sum]
  -- Trim `Icc 1 m` to `Icc 1 (m / 2)` since for `n > m / 2`, `2 * n > m`!
  have htrim : ∑ n ∈ Icc 1 m,
      coeff m (C ((1 : ℚ) / (n : ℚ)) * (gPoly n * X ^ (2 * n))) =
      ∑ n ∈ Icc 1 (m / 2),
        coeff m (C ((1 : ℚ) / (n : ℚ)) * (gPoly n * X ^ (2 * n))) := by
    symm
    refine sum_subset (by intro n hn; simp only [mem_Icc] at hn ⊢; exact ⟨hn.1, by omega⟩) ?_
    intro n hn hnot
    simp only [mem_Icc] at hn hnot
    rw [coeff_C_mul, mul_comm (gPoly n), coeff_X_pow_mul', if_neg (by omega), mul_zero]
  rw [htrim, sum_range_succ']
  simp only [Lpoly, coeff_mk, ↓reduceIte, map_zero, add_zero]
  refine sum_nbij (fun n => n + 1) ?_ ?_ ?_ ?_
  · intro n hn; simp only [mem_range, mem_Icc] at hn ⊢; omega
  · intro a _ b _ hab; dsimp only at hab; omega
  · intro n hn; simp only [mem_coe, mem_Icc] at hn
    exact ⟨n - 1, mem_coe.mpr (mem_range.mpr (by omega)), by dsimp only; omega⟩
  · intro n hn
    simp only [mem_range] at hn
    rw [if_neg (by omega), coeff_C_mul, mul_comm (gPoly (n + 1)),
        coeff_X_pow_mul', if_pos (by omega)]
    simp only [evalPoly, map_mul, aeval_C]
    rw [show Polynomial.aeval (1 + X) (legPoly (n + 1)) = gPoly (n + 1) from evalPoly_legPoly (n + 1)]
    change coeff (m - 2 * (n + 1)) (C ((1 : ℚ) / ((n + 1 : ℕ) : ℚ)) * gPoly (n + 1)) = _
    rw [coeff_C_mul]

private noncomputable def Etrunc (N : ℕ) : PowerSeries (Polynomial ℚ) :=
  ∑ k ∈ range (N + 1),
    C (Polynomial.C ((1 : ℚ) / (factorial k : ℚ))) * Lpoly ^ k

private lemma Lpoly_pow_lt (k n : ℕ) (h : n < k) : coeff n (Lpoly ^ k) = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
      rw [pow_succ, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (Lpoly ^ k) * coeff b Lpoly)]
      refine sum_eq_zero fun a ha => ?_
      have han : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
      by_cases hlt : a < k
      · rw [ih a hlt, zero_mul]
      · rw [show n - a = 0 by omega]; simp [Lpoly]

private lemma Etrunc_agree (N₁ N₂ n : ℕ) (h1 : n ≤ N₁) (h2 : n ≤ N₂) :
    coeff n (Etrunc N₁) = coeff n (Etrunc N₂) := by
  have htrim : ∀ N, n ≤ N → coeff n (Etrunc N) = coeff n (Etrunc n) := by
    intro N hN
    simp only [Etrunc, map_sum, coeff_C_mul]
    symm
    refine sum_subset (Finset.range_mono (by omega : n + 1 ≤ N + 1)) ?_
    intro k hk hnot
    simp only [mem_range] at hk hnot
    rw [Lpoly_pow_lt k n (by omega), mul_zero]
  rw [htrim N₁ h1, htrim N₂ h2]

private noncomputable def Epoly : PowerSeries (Polynomial ℚ) :=
  mk fun n => coeff n (Etrunc n)

private lemma coeff_Epoly_eq_Etrunc (N n : ℕ) (hn : n ≤ N) :
    coeff n Epoly = coeff n (Etrunc N) := by
  rw [Epoly, coeff_mk]
  exact Etrunc_agree n N n (le_refl n) hn

private lemma Epoly_ode :
    X * derivative (Polynomial ℚ) Epoly = Epoly * (Pseries - 1) := by
  have hdL : X * derivative (Polynomial ℚ) Lpoly = Pseries - 1 := by
    apply ext; intro n
    cases n with
    | zero =>
        rw [coeff_zero_X_mul, map_sub, PowerSeries.coeff_one, if_pos rfl]
        simp [Pseries, legPoly]
    | succ n =>
        rw [coeff_succ_X_mul, coeff_derivative, map_sub,
            PowerSeries.coeff_one, if_neg (by omega), sub_zero]
        simp only [Lpoly, Pseries, coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
        have hpos : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [show ((n : Polynomial ℚ) + 1) = Polynomial.C ((n + 1 : ℕ) : ℚ) by rw [map_natCast]; push_cast; ring,
            mul_comm (Polynomial.C ((1 : ℚ) / ((n + 1 : ℕ) : ℚ)) * legPoly (n + 1)), ← mul_assoc,
            ← map_mul, mul_one_div_cancel hpos, map_one, one_mul]
  apply ext; intro n
  -- Compare with `Etrunc n`!
  have hdE : X * derivative (Polynomial ℚ) (Etrunc n) =
      (Etrunc n - C (Polynomial.C ((1 : ℚ) / (factorial n : ℚ))) * Lpoly ^ n) * (Pseries - 1) := by
    have hderiv : derivative (Polynomial ℚ) (Etrunc n) =
        (∑ k ∈ range n, C (Polynomial.C ((1 : ℚ) / (factorial k : ℚ))) * Lpoly ^ k) *
          derivative (Polynomial ℚ) Lpoly := by
      simp only [Etrunc, map_sum]
      rw [sum_range_succ']
      have hd1 : derivative (Polynomial ℚ) (1 : PowerSeries (Polynomial ℚ)) = 0 := by
        simp
      simp only [pow_zero, Nat.factorial_zero, cast_one, div_one, map_one, one_mul,
        hd1, add_zero, sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [ps_deriv_mul, derivative_C, mul_zero, add_zero,
          ps_deriv_pow, Nat.add_sub_cancel]
      have hc : C (Polynomial.C ((1 : ℚ) / (factorial (k + 1) : ℚ))) *
          ((k + 1 : ℕ) : PowerSeries (Polynomial ℚ)) =
          C (Polynomial.C ((1 : ℚ) / (factorial k : ℚ))) := by
        rw [show ((k + 1 : ℕ) : PowerSeries (Polynomial ℚ)) = C (Polynomial.C ((k + 1 : ℕ) : ℚ)) by
          rw [map_natCast, map_natCast], ← map_mul, ← map_mul]
        congr 2
        rw [factorial_succ, cast_mul]
        have hpos : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp [hpos]
      calc C (Polynomial.C ((1 : ℚ) / (factorial (k + 1) : ℚ))) *
            (((k + 1 : ℕ) : PowerSeries (Polynomial ℚ)) * Lpoly ^ k * derivative (Polynomial ℚ) Lpoly)
        _ = (C (Polynomial.C ((1 : ℚ) / (factorial (k + 1) : ℚ))) *
              ((k + 1 : ℕ) : PowerSeries (Polynomial ℚ))) * (Lpoly ^ k * derivative (Polynomial ℚ) Lpoly) := by ring
        _ = C (Polynomial.C ((1 : ℚ) / (factorial k : ℚ))) * Lpoly ^ k *
              derivative (Polynomial ℚ) Lpoly := by rw [hc]; ring
    have hsplit : ∑ k ∈ range n, C (Polynomial.C ((1 : ℚ) / (factorial k : ℚ))) * Lpoly ^ k =
        Etrunc n - C (Polynomial.C ((1 : ℚ) / (factorial n : ℚ))) * Lpoly ^ n := by
      rw [Etrunc, Finset.sum_range_succ]; ring
    rw [hderiv, hsplit]
    calc X * ((Etrunc n - C (Polynomial.C ((1 : ℚ) / (factorial n : ℚ))) * Lpoly ^ n) *
            derivative (Polynomial ℚ) Lpoly)
      _ = (Etrunc n - C (Polynomial.C ((1 : ℚ) / (factorial n : ℚ))) * Lpoly ^ n) *
            (X * derivative (Polynomial ℚ) Lpoly) := by ring
      _ = (Etrunc n - C (Polynomial.C ((1 : ℚ) / (factorial n : ℚ))) * Lpoly ^ n) * (Pseries - 1) := by
            rw [hdL]
  have hLHS : coeff n (X * derivative (Polynomial ℚ) Epoly) =
      coeff n (X * derivative (Polynomial ℚ) (Etrunc n)) := by
    cases n with
    | zero => simp [coeff_zero_X_mul]
    | succ m =>
        rw [coeff_succ_X_mul, coeff_succ_X_mul,
            coeff_derivative, coeff_derivative,
            coeff_Epoly_eq_Etrunc (m + 1) (m + 1) (le_refl _)]
  have hRHS : coeff n (Epoly * (Pseries - 1)) =
      coeff n (Etrunc n * (Pseries - 1)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a Epoly * coeff b (Pseries - 1)),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (Etrunc n) * coeff b (Pseries - 1))]
    refine sum_congr rfl fun a ha => ?_
    rw [coeff_Epoly_eq_Etrunc n a (Nat.lt_succ_iff.mp (mem_range.mp ha))]
  have htail0 : coeff n
      ((C (Polynomial.C ((1 : ℚ) / (factorial n : ℚ))) * Lpoly ^ n) * (Pseries - 1)) = 0 := by
    rw [mul_assoc, coeff_C_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (Lpoly ^ n) * coeff b (Pseries - 1))]
    have hsum : ∑ a ∈ range (n + 1), coeff a (Lpoly ^ n) * coeff (n - a) (Pseries - 1) = 0 := by
      refine sum_eq_zero fun a ha => ?_
      have han : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
      by_cases heq : a = n
      · subst heq; rw [Nat.sub_self, map_sub, PowerSeries.coeff_one, if_pos rfl]
        simp [Pseries, legPoly]
      · rw [Lpoly_pow_lt n a (by omega), zero_mul]
    rw [hsum, mul_zero]
  rw [hLHS, hdE, sub_mul, map_sub, htail0, sub_zero, hRHS]

private lemma Epoly_quad :
    C Polynomial.X * X ^ 2 * Epoly ^ 2 -
      (1 - C (1 + Polynomial.X) * X) * Epoly + 1 = 0 := by
  set R : PowerSeries (Polynomial ℚ) := Dpoly * Pseries
  have hRP : R * Pseries = 1 := by
    calc R * Pseries = Dpoly * Pseries ^ 2 := by simp only [R]; ring
      _ = 1 := Dpoly_mul_Pseries_sq
  have hR2 : R ^ 2 = Dpoly := by
    calc R ^ 2 = Dpoly * (Dpoly * Pseries ^ 2) := by simp only [R]; ring
      _ = Dpoly := by rw [Dpoly_mul_Pseries_sq, mul_one]
  set Q : PowerSeries (Polynomial ℚ) :=
    C (Polynomial.C (1 / 2 : ℚ)) * (1 - C (1 + Polynomial.X) * X + R)
  have h2half : C (Polynomial.C (2 : ℚ)) * C (Polynomial.C (1 / 2 : ℚ)) = 1 := by
    rw [← map_mul, ← map_mul]; norm_num
  have h2Q : C (Polynomial.C (2 : ℚ)) * Q =
      1 - C (1 + Polynomial.X) * X + R := by
    simp only [Q, ← mul_assoc, h2half, one_mul]
  -- Prove `X * Q' = -Q * (Pseries - 1)` by multiplying by `2 * R` (whose inverse is `(1/2) * Pseries`)!
  have hd1 : derivative (Polynomial ℚ) (1 : PowerSeries (Polynomial ℚ)) = 0 := by
    simp
  have hR_deriv : C (Polynomial.C (2 : ℚ)) * (R * derivative (Polynomial ℚ) R) =
      -C (Polynomial.C (2 : ℚ)) *
        (C (1 + Polynomial.X) - C ((1 - Polynomial.X) ^ 2) * X) := by
    have hd := congrArg (derivative (Polynomial ℚ)) hR2
    rw [ps_deriv_pow, show 2 - 1 = 1 by rfl, pow_one] at hd
    have h2 : ((2 : ℕ) : PowerSeries (Polynomial ℚ)) = C (Polynomial.C 2) := by
      rw [← map_natCast C, ← map_natCast Polynomial.C]; norm_num
    rw [h2] at hd
    have hRmul : C (Polynomial.C 2) * (R * derivative (Polynomial ℚ) R) =
        C (Polynomial.C 2) * R * derivative (Polynomial ℚ) R := by ring
    rw [hRmul, hd]
    simp only [Dpoly, map_add, map_sub, hd1, ps_deriv_mul,
      derivative_C, derivative_X, ps_deriv_pow,
      mul_one, mul_zero, add_zero, zero_sub, Nat.reduceSub, pow_one, h2,
      map_mul C, map_add C, map_one]
    ring
  have hRR' : R * derivative (Polynomial ℚ) R =
      -(C (1 + Polynomial.X) - C ((1 - Polynomial.X) ^ 2) * X) := by
    have h := congrArg (fun z => C (Polynomial.C (1 / 2 : ℚ)) * z) hR_deriv
    linear_combination h - (R * derivative (Polynomial ℚ) R) * h2half -
      (C (1 + Polynomial.X) - C ((1 - Polynomial.X) ^ 2) * X) * h2half
  have h2Q' : C (Polynomial.C (2 : ℚ)) * derivative (Polynomial ℚ) Q =
      -C (1 + Polynomial.X) + derivative (Polynomial ℚ) R := by
    have h := congrArg (derivative (Polynomial ℚ)) h2Q
    rw [ps_deriv_mul (C (Polynomial.C (2 : ℚ))) Q, derivative_C, mul_zero, add_zero,
        map_add, map_sub, hd1, zero_sub,
        ps_deriv_mul (C (1 + Polynomial.X)) X, derivative_C,
        derivative_X, mul_one, mul_zero, add_zero] at h
    exact h
  have hQ_ode_mul : C (Polynomial.C (2 : ℚ)) * R * (X * derivative (Polynomial ℚ) Q) =
      C (Polynomial.C (2 : ℚ)) * R * (-Q * (Pseries - 1)) := by
    have hLHS : C (Polynomial.C (2 : ℚ)) * R * (X * derivative (Polynomial ℚ) Q) =
        X * (R * (-C (1 + Polynomial.X) + derivative (Polynomial ℚ) R)) := by
      rw [← h2Q']; ring
    have hRHS : C (Polynomial.C (2 : ℚ)) * R * (-Q * (Pseries - 1)) =
        -(1 - C (1 + Polynomial.X) * X + R) * (1 - R) := by
      calc C (Polynomial.C (2 : ℚ)) * R * (-Q * (Pseries - 1))
        _ = -(C (Polynomial.C (2 : ℚ)) * Q) * (R * Pseries - R) := by ring
        _ = -(1 - C (1 + Polynomial.X) * X + R) * (1 - R) := by rw [h2Q, hRP]
    rw [hLHS, hRHS, mul_add, hRR']
    have hD_exp : Dpoly = 1 - C (Polynomial.C 2) * C (1 + Polynomial.X) * X +
        C ((1 - Polynomial.X) ^ 2) * X ^ 2 := by
      simp only [Dpoly, map_mul]
    have h2eq : C (Polynomial.C (2 : ℚ)) = 2 := by
      rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, map_natCast, map_natCast]; norm_num
    rw [h2eq] at hD_exp
    have hR2' : R ^ 2 = 1 - 2 * C (1 + Polynomial.X) * X +
        C ((1 - Polynomial.X) ^ 2) * X ^ 2 := hR2.trans hD_exp
    linear_combination -hR2'
  have hQ_ode : X * derivative (Polynomial ℚ) Q = -Q * (Pseries - 1) := by
    have h := congrArg (fun z => C (Polynomial.C (1 / 2 : ℚ)) * Pseries * z) hQ_ode_mul
    have hinv : C (Polynomial.C (1 / 2 : ℚ)) * Pseries * (C (Polynomial.C (2 : ℚ)) * R) = 1 := by
      calc C (Polynomial.C (1 / 2 : ℚ)) * Pseries * (C (Polynomial.C (2 : ℚ)) * R)
        _ = (C (Polynomial.C (2 : ℚ)) * C (Polynomial.C (1 / 2 : ℚ))) * (R * Pseries) := by ring
        _ = 1 := by rw [h2half, hRP, mul_one]
    linear_combination h - (X * derivative (Polynomial ℚ) Q) * hinv +
      (-Q * (Pseries - 1)) * hinv
  have hQE : Q * Epoly = 1 := by
    have hd : X * derivative (Polynomial ℚ) (Q * Epoly - 1) = 0 := by
      rw [map_sub, hd1, sub_zero, ps_deriv_mul, mul_add]
      calc X * (Q * derivative (Polynomial ℚ) Epoly) +
            X * (Epoly * derivative (Polynomial ℚ) Q)
        _ = Q * (X * derivative (Polynomial ℚ) Epoly) +
            Epoly * (X * derivative (Polynomial ℚ) Q) := by ring
        _ = Q * (Epoly * (Pseries - 1)) + Epoly * (-Q * (Pseries - 1)) := by rw [hQ_ode, Epoly_ode]
        _ = 0 := by ring
    have hd0 : derivative (Polynomial ℚ) (Q * Epoly - 1) = 0 := by
      apply ext; intro n
      have h := congrArg (coeff (n + 1)) hd
      rw [coeff_succ_X_mul, map_zero] at h
      exact h
    have h0 : coeff 0 (Q * Epoly - 1) = 0 := by
      rw [map_sub, coeff_zero_eq_constantCoeff, map_mul, map_one]
      have hD0 : constantCoeff Dpoly = 1 := by
        simp [Dpoly, map_add, map_sub, map_mul, map_pow, constantCoeff_X]
      have hP0 : constantCoeff Pseries = 1 := by
        rw [← coeff_zero_eq_constantCoeff]; simp [Pseries, legPoly]
      have hQ0 : constantCoeff Q = 1 := by
        simp only [Q, R, map_mul, map_add, map_sub, map_one, constantCoeff_C,
          constantCoeff_X, hD0, hP0, mul_zero, sub_zero, mul_one]
        have : (1 : Polynomial ℚ) + 1 = Polynomial.C 2 := by rw [map_ofNat]; ring
        rw [this, ← map_mul]; norm_num
      have hE0 : constantCoeff Epoly = 1 := by
        rw [← coeff_zero_eq_constantCoeff, coeff_Epoly_eq_Etrunc 0 0 (le_refl 0)]
        simp [Etrunc]
      rw [hQ0, hE0]; ring
    exact sub_eq_zero.mp (eq_of_derivative_eq_zero _ h0 hd0)
  -- Finally deduce the quadratic `C T * Y^2 * Epoly^2 - (1 - C (1 + T) * Y) * Epoly + 1 = 0`!
  have hdiff_sq : (1 - C (1 + Polynomial.X) * X) ^ 2 - R ^ 2 =
      C (Polynomial.C (4 : ℚ)) * C Polynomial.X * X ^ 2 := by
    rw [hR2, Dpoly]
    have h2 : C (Polynomial.C (2 : ℚ) * (1 + Polynomial.X)) =
        C (Polynomial.C (2 : ℚ)) * C (1 + Polynomial.X) := map_mul _ _ _
    have h4 : C (Polynomial.C (4 : ℚ)) * C Polynomial.X =
        C ((1 + Polynomial.X) ^ 2 - (1 - Polynomial.X) ^ 2) := by
      rw [← map_mul]; congr 1
      have : Polynomial.C (4 : ℚ) = 4 := by rw [map_ofNat]
      rw [this]; ring
    have h2eq : C (Polynomial.C (2 : ℚ)) = 2 := by
      rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, map_natCast, map_natCast]; norm_num
    rw [h2, h2eq, h4, map_sub, map_pow, map_pow]
    ring
  have h2eq : C (Polynomial.C (2 : ℚ)) = 2 := by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, map_natCast, map_natCast]; norm_num
  have h4eq : C (Polynomial.C (4 : ℚ)) = 4 := by
    rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num, map_natCast, map_natCast]; norm_num
  rw [h2eq] at h2Q
  rw [h4eq] at hdiff_sq
  have hQE2 : (1 - C (1 + Polynomial.X) * X + R) * Epoly = 2 := by
    linear_combination -Epoly * h2Q + 2 * hQE
  have h4quad : 4 * (C Polynomial.X * X ^ 2 * Epoly ^ 2 -
      (1 - C (1 + Polynomial.X) * X) * Epoly + 1) = 0 := by
    linear_combination -Epoly ^ 2 * hdiff_sq +
      ((1 - C (1 + Polynomial.X) * X - R) * Epoly - 2) * hQE2
  have h4ne : (4 : PowerSeries (Polynomial ℚ)) ≠ 0 := by
    intro h
    have h0 := congrArg (coeff 0) h
    rw [coeff_zero_eq_constantCoeff, map_ofNat, map_zero] at h0
    exact absurd h0 (by norm_num)
  exact (mul_eq_zero.mp h4quad).resolve_left h4ne

private lemma evalSub_Epoly_eq_balaExp : evalSub Epoly = balaExp := by
  have hL0 : coeff 0 balaLog = 0 := by
    rw [← evalSub_Lpoly, coeff_evalSub]
    simp [Lpoly]
  have hL_pow_lt : ∀ k m, m < k → coeff m (balaLog ^ k) = 0 := by
    intro k; induction k with
    | zero => intro m hm; omega
    | succ k ih =>
        intro m hm
        rw [pow_succ, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (balaLog ^ k) * coeff b balaLog)]
        refine sum_eq_zero fun a ha => ?_
        have ham : a ≤ m := Nat.lt_succ_iff.mp (mem_range.mp ha)
        by_cases hlt : a < k
        · rw [ih a hlt, zero_mul]
        · rw [show m - a = 0 by omega, hL0, mul_zero]
  have hE_ode : X * derivative ℚ balaExp =
      balaExp * (X * derivative ℚ balaLog) := by
    apply ext; intro n
    cases n with
    | zero =>
        rw [coeff_zero_X_mul, coeff_zero_eq_constantCoeff, map_mul,
            ← coeff_zero_eq_constantCoeff, coeff_zero_X_mul, mul_zero]
    | succ n =>
        rw [coeff_succ_X_mul, coeff_derivative, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun a b => coeff a balaExp * coeff b (X * derivative ℚ balaLog))]
        rw [Finset.sum_range_succ, Nat.sub_self, coeff_zero_X_mul, mul_zero, add_zero]
        simp only [balaExp, coeff_mk, expCoeffs]
        have hpos : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [show ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) by push_cast; ring, div_mul_cancel₀ _ hpos,
            Fin.sum_univ_eq_sum_range (fun k =>
          ((k + 1 : ℕ) : ℚ) * coeff (k + 1) balaLog * expCoeffs balaLog (n - k))]
        refine sum_nbij (fun k => n - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [mem_range] at hk ⊢; omega
        · intro a ha b hb hab
          simp only [mem_coe, mem_range] at ha hb
          dsimp only at hab; omega
        · intro j hj
          simp only [mem_coe, mem_range] at hj
          exact ⟨n - j, mem_coe.mpr (mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro k hk
          simp only [mem_range] at hk
          rw [show n + 1 - (n - k) = k + 1 by omega, coeff_succ_X_mul,
              coeff_derivative]
          push_cast; ring
  -- Show `evalSub (Etrunc m)` agrees with `balaExp` through degree `m`, AND with `evalSub Epoly` at degree `m`!
  apply ext; intro m
  have h1 : coeff m (evalSub Epoly) = coeff m (evalSub (Etrunc m)) := by
    rw [coeff_evalSub, coeff_evalSub]
    refine sum_congr rfl fun n hn => ?_
    have hnm : n ≤ m := by have := mem_range.mp hn; omega
    rw [coeff_Epoly_eq_Etrunc m n hnm]
  rw [h1]
  have heval_trunc : evalSub (Etrunc m) =
      ∑ k ∈ range (m + 1), C ((1 : ℚ) / (factorial k : ℚ)) * balaLog ^ k := by
    simp only [Etrunc, evalSub_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [evalSub_mul, evalSub_C, evalSub_pow, evalSub_Lpoly]
    simp only [evalPoly, aeval_C]
    rfl
  set T := ∑ k ∈ range (m + 1), C ((1 : ℚ) / (factorial k : ℚ)) * balaLog ^ k
  have hT_ode : ∀ r ≤ m,
      coeff r (X * derivative ℚ T) =
      coeff r (T * (X * derivative ℚ balaLog)) := by
    have hdT : X * derivative ℚ T =
        (T - C ((1 : ℚ) / (factorial m : ℚ)) * balaLog ^ m) *
          (X * derivative ℚ balaLog) := by
      have hderiv : derivative ℚ T =
          (∑ k ∈ range m, C ((1 : ℚ) / (factorial k : ℚ)) * balaLog ^ k) *
            derivative ℚ balaLog := by
        simp only [T, map_sum]
        rw [sum_range_succ']
        simp only [pow_zero, Nat.factorial_zero, cast_one, div_one, map_one, one_mul,
          Derivation.map_one_eq_zero, add_zero, sum_mul]
        refine sum_congr rfl fun k _ => ?_
        rw [Derivation.leibniz, derivative_C, smul_eq_mul, smul_eq_mul,
            mul_zero, add_zero, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
        have hc : C ((1 : ℚ) / (factorial (k + 1) : ℚ)) * ((k + 1 : ℕ) : PowerSeries ℚ) =
            C ((1 : ℚ) / (factorial k : ℚ)) := by
          rw [show ((k + 1 : ℕ) : PowerSeries ℚ) = C ((k + 1 : ℕ) : ℚ) by rw [map_natCast],
              ← map_mul]
          congr 1; rw [factorial_succ, cast_mul]
          have hpos : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          field_simp [hpos]
        calc C ((1 : ℚ) / (factorial (k + 1) : ℚ)) *
              (((k + 1 : ℕ) : PowerSeries ℚ) * (balaLog ^ k * derivative ℚ balaLog))
          _ = (C ((1 : ℚ) / (factorial (k + 1) : ℚ)) * ((k + 1 : ℕ) : PowerSeries ℚ)) *
                (balaLog ^ k * derivative ℚ balaLog) := by ring
          _ = C ((1 : ℚ) / (factorial k : ℚ)) * balaLog ^ k *
                derivative ℚ balaLog := by rw [hc]; ring
      have hsplit : ∑ k ∈ range m, C ((1 : ℚ) / (factorial k : ℚ)) * balaLog ^ k =
          T - C ((1 : ℚ) / (factorial m : ℚ)) * balaLog ^ m := by
        dsimp only [T]; rw [Finset.sum_range_succ]; ring
      rw [hderiv, hsplit]; ring
    intro r hr
    rw [hdT, sub_mul, map_sub]
    have htail : coeff r
        ((C ((1 : ℚ) / (factorial m : ℚ)) * balaLog ^ m) *
          (X * derivative ℚ balaLog)) = 0 := by
      rw [mul_assoc, coeff_C_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => coeff a (balaLog ^ m) * coeff b (X * derivative ℚ balaLog))]
      have hsum : ∑ a ∈ range (r + 1),
          coeff a (balaLog ^ m) * coeff (r - a) (X * derivative ℚ balaLog) = 0 := by
        refine sum_eq_zero fun a ha => ?_
        have har : a ≤ r := Nat.lt_succ_iff.mp (mem_range.mp ha)
        by_cases hlt : a < m
        · rw [hL_pow_lt m a hlt, zero_mul]
        · rw [show r - a = 0 by omega, coeff_zero_X_mul, mul_zero]
      rw [hsum, mul_zero]
    rw [htail, sub_zero]
  have hT_eq : ∀ r ≤ m, coeff r T = coeff r balaExp := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr
      cases r with
      | zero =>
          simp only [T, map_sum, coeff_C_mul]
          rw [sum_range_succ']
          have hrest : ∑ k ∈ range m, ((1 : ℚ) / (factorial (k + 1) : ℚ)) *
              coeff 0 (balaLog ^ (k + 1)) = 0 := by
            refine sum_eq_zero fun k _ => by rw [hL_pow_lt (k + 1) 0 (by omega), mul_zero]
          rw [hrest, zero_add]
          simp [balaExp, expCoeffs]
      | succ r =>
          have h1 := hT_ode (r + 1) hr
          have h2 := congrArg (coeff (r + 1)) hE_ode
          rw [coeff_succ_X_mul, coeff_derivative] at h1 h2
          have hmul_eq : coeff (r + 1) (T * (X * derivative ℚ balaLog)) =
              coeff (r + 1) (balaExp * (X * derivative ℚ balaLog)) := by
            rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun a b => coeff a T * coeff b (X * derivative ℚ balaLog)),
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun a b => coeff a balaExp * coeff b (X * derivative ℚ balaLog))]
            refine sum_congr rfl fun a ha => ?_
            have har : a ≤ r + 1 := Nat.lt_succ_iff.mp (mem_range.mp ha)
            by_cases heq : a = r + 1
            · subst heq; rw [Nat.sub_self, coeff_zero_X_mul, mul_zero, mul_zero]
            · rw [ih a (by omega) (by omega)]
          have hpos : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have hr1 : ((r : ℚ) + 1) = ((r + 1 : ℕ) : ℚ) := by push_cast; ring
          rw [hr1] at h1 h2
          have heq : coeff (r + 1) T * ((r + 1 : ℕ) : ℚ) =
              coeff (r + 1) balaExp * ((r + 1 : ℕ) : ℚ) := by
            rw [h1, h2, hmul_eq]
          exact mul_right_cancel₀ hpos heq
  rw [heval_trunc]
  exact hT_eq m (le_refl m)

theorem main_proof :
    ∀ A : PowerSeries ℚ,
      coeff 0 A = 1 →
      X * (1 + X) * A ^ 2 -
        (1 + C 2 * X - X ^ 3) * A +
        (1 + X - X ^ 2) = 0 →
      A = 1 + X ^ 3 * balaExp := by
  intro A hA0 hAeq
  have hEquad : (1 + X) * X ^ 4 * balaExp ^ 2 -
      (1 - (C 2 + X) * X ^ 2) * balaExp + 1 = 0 := by
    have h := congrArg evalSub Epoly_quad
    rw [evalSub_add, evalSub_sub, evalSub_one, evalSub_mul, evalSub_mul, evalSub_mul,
        evalSub_sub, evalSub_one, evalSub_mul, evalSub_C, evalSub_C, evalSub_pow, evalSub_pow,
        evalSub_X, evalSub_Epoly_eq_balaExp] at h
    have h0 : evalSub 0 = 0 := by
      apply ext; intro m; simp [coeff_evalSub]
    rw [h0] at h
    have hT : evalPoly Polynomial.X = 1 + X := by simp [evalPoly]
    have h1T : evalPoly (1 + Polynomial.X) = C 2 + X := by
      simp only [evalPoly, map_add, map_one, aeval_X]
      have h2 : C (2 : ℚ) = 2 := by rw [map_ofNat]
      rw [h2]; ring
    rw [hT, h1T, ← pow_mul] at h
    exact h
  set A₀ : PowerSeries ℚ := 1 + X ^ 3 * balaExp
  have hA₀0 : coeff 0 A₀ = 1 := by
    simp only [A₀, map_add, PowerSeries.coeff_one, coeff_X_pow_mul',
      show ¬ 3 ≤ 0 by omega, ↓reduceIte, add_zero]
  have hA₀eq : X * (1 + X) * A₀ ^ 2 -
      (1 + C 2 * X - X ^ 3) * A₀ +
      (1 + X - X ^ 2) = 0 := by
    have h2 : C (2 : ℚ) = 2 := by rw [map_ofNat]
    simp only [A₀, h2] at hEquad ⊢
    linear_combination X ^ 3 * hEquad
  -- `(A - A₀) * (1 + 2X - X^3 - X(1+X)(A + A₀)) = 0`!
  have hfactor : (A - A₀) * (1 + C 2 * X - X ^ 3 -
      X * (1 + X) * (A + A₀)) = 0 := by
    linear_combination hA₀eq - hAeq
  set U : PowerSeries ℚ := 1 + C 2 * X - X ^ 3 -
      X * (1 + X) * (A + A₀)
  have hU0 : coeff 0 U = 1 := by
    simp only [U, map_sub, map_add, PowerSeries.coeff_one,
      coeff_C_mul, coeff_zero_X, mul_zero, add_zero,
      coeff_X_pow, show (0 : ℕ) ≠ 3 by omega, ↓reduceIte, sub_zero,
      mul_assoc, coeff_zero_X_mul]
  have hdiff0 : ∀ n : ℕ, coeff n (A - A₀) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have h := congrArg (coeff n) hfactor
      rw [map_zero, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (A - A₀) * coeff b U),
          Finset.sum_range_succ, Nat.sub_self, hU0, mul_one] at h
      have hrest : ∑ a ∈ range n, coeff a (A - A₀) * coeff (n - a) U = 0 :=
        sum_eq_zero fun a ha => by rw [ih a (mem_range.mp ha), zero_mul]
      rw [hrest, zero_add] at h
      exact h
  apply ext; intro n
  exact sub_eq_zero.mp (by simpa using hdiff0 n)


/-! ### The Dyck path count: first-return decomposition -/

namespace DyckPart

open DyckStep

def F (p : ℤ) (s e : Bool) (u : List DyckStep) (b : DyckStep) (v : List DyckStep) : Prop :=
  (b = U → ((u.getLast? = some U ∨ (u = [] ∧ s = true)) ∨ v.head? = some U) ∧
      (v.head? = some D → Odd (p + height u + 1))) ∧
  (b = D → (u.getLast? = some D ∨ v.head? = some D) ∨ (v = [] ∧ e = true))

def Good (p : ℤ) (s e : Bool) (l : List DyckStep) : Prop :=
  ∀ u b v, l = u ++ b :: v → F p s e u b v

lemma height_append (x y : List DyckStep) : height (x ++ y) = height x + height y := by
  simp [height]

lemma height_cons (b : DyckStep) (y : List DyckStep) :
    height (b :: y) = (if b = U then 1 else -1) + height y := by
  simp [height]

lemma height_nil : height [] = 0 := by simp [height]

lemma forall_split_append (P w : List DyckStep)
    (G : List DyckStep → DyckStep → List DyckStep → Prop) :
    (∀ u b v, P ++ w = u ++ b :: v → G u b v) ↔
    (∀ u b v, P = u ++ b :: v → G u b (v ++ w)) ∧
      (∀ u b v, w = u ++ b :: v → G (P ++ u) b v) := by
  constructor
  · intro h
    exact ⟨fun u b v hP => h u b (v ++ w) (by simp [hP]),
      fun u b v hw => h (P ++ u) b v (by simp [hw])⟩
  · rintro ⟨h1, h2⟩ u b v huv
    rcases List.append_eq_append_iff.mp huv with ⟨a', rfl, hw⟩ | ⟨c', hP, hc⟩
    · exact h2 a' b v hw
    · cases c' with
      | nil =>
        simp only [List.append_nil, List.nil_append] at hP hc
        subst hP
        have := h2 [] b v hc.symm
        simpa using this
      | cons x c'' =>
        simp only [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact h1 u b c'' hP

lemma forall_split_single (x : DyckStep)
    (G : List DyckStep → DyckStep → List DyckStep → Prop) :
    (∀ u b v, [x] = u ++ b :: v → G u b v) ↔ G [] x [] := by
  constructor
  · intro h; exact h [] x [] rfl
  · intro h u b v huv
    cases u with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at huv
      obtain ⟨rfl, rfl⟩ := huv
      exact h
    | cons y u' =>
      simp only [List.cons_append, List.cons.injEq] at huv
      have := huv.2
      simp at this

lemma good_nil (p : ℤ) (s e : Bool) : Good p s e [] := by
  intro u b v h
  simp at h

lemma good_append (p : ℤ) (s e : Bool) (P w : List DyckStep)
    (hP : P.getLast? = some D) (hw : w.head? = some U) (hh : height P = 0) :
    Good p s e (P ++ w) ↔ Good p s false P ∧ Good p false e w := by
  unfold Good
  rw [forall_split_append]
  have hPne : P ≠ [] := by rintro rfl; simp at hP
  have hwne : w ≠ [] := by rintro rfl; simp at hw
  apply and_congr
  · apply forall_congr'; intro u; apply forall_congr'; intro b; apply forall_congr'; intro v
    constructor
    · intro h hPe
      have h' := h hPe
      subst hPe
      cases v with
      | nil =>
        simp at hP
        subst hP
        simp_all [F]
      | cons y v' =>
        simp_all [F]
    · intro h hPe
      have h' := h hPe
      subst hPe
      cases v with
      | nil =>
        simp at hP
        subst hP
        simp_all [F]
      | cons y v' =>
        simp_all [F]
  · apply forall_congr'; intro u; apply forall_congr'; intro b; apply forall_congr'; intro v
    constructor
    · intro h hwe
      have h' := h hwe
      subst hwe
      cases u with
      | nil =>
        simp at hw
        subst hw
        simp_all [F, height_append, height_nil]
      | cons y u' =>
        have hl : (P ++ y :: u').getLast? = (y :: u').getLast? :=
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
        simp only [F, hl, height_append, hh, zero_add] at h' ⊢
        simp_all
    · intro h hwe
      have h' := h hwe
      subst hwe
      cases u with
      | nil =>
        simp at hw
        subst hw
        simp_all [F, height_append, height_nil]
      | cons y u' =>
        have hl : (P ++ y :: u').getLast? = (y :: u').getLast? :=
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
        simp only [F, hl, height_append, hh, zero_add] at h' ⊢
        simp_all

lemma good_nest (p : ℤ) (s e : Bool) (R : List DyckStep)
    (hR1 : R.head? = some U) (hR2 : R.getLast? = some D) :
    Good p s e ([U] ++ R ++ [D]) ↔ Good (p + 1) true true R := by
  have hRne : R ≠ [] := by rintro rfl; simp at hR1
  unfold Good
  rw [List.append_assoc, forall_split_append, forall_split_single, forall_split_append,
    forall_split_single]
  have hA : F p s e [] U ([] ++ (R ++ [D])) := by
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hRne
    simp_all [F]
  have hUR : (U :: R).getLast? = some D := by
    rw [show U :: R = [U] ++ R from rfl, List.getLast?_append_of_ne_nil _ hRne]; exact hR2
  have hB : F p s e ([U] ++ (R ++ [])) D [] := by
    simp [F, hUR]
  simp only [hA, hB, true_and, and_true]
  apply forall_congr'; intro u; apply forall_congr'; intro b; apply forall_congr'; intro v
  constructor
  · intro h hRe
    have h' := h hRe
    subst hRe
    cases v with
    | nil =>
      simp at hR2
      subst hR2
      cases u <;> simp_all [F]
    | cons z v' =>
      cases u <;> simp_all [F, height_append, height_cons, height_nil, add_assoc]
  · intro h hRe
    have h' := h hRe
    subst hRe
    cases v with
    | nil =>
      simp at hR2
      subst hR2
      cases u <;> simp_all [F]
    | cons z v' =>
      cases u <;> simp_all [F, height_append, height_cons, height_nil, add_assoc]

lemma good_UD (p : ℤ) (s e : Bool) :
    Good p s e [U, D] ↔ s = true ∧ e = true ∧ Odd (p + 1) := by
  unfold Good
  rw [show [U, D] = [U] ++ [D] from rfl, forall_split_append, forall_split_single,
    forall_split_single]
  simp [F, height_nil]
  tauto

lemma odd_add_two_iff (x : ℤ) : Odd (x + 2) ↔ Odd x :=
  ⟨fun ⟨k, hk⟩ => ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ => ⟨k + 1, by omega⟩⟩

lemma good_add_two (p : ℤ) (s e : Bool) (l : List DyckStep) :
    Good (p + 2) s e l ↔ Good p s e l := by
  unfold Good F
  have : ∀ h : ℤ, Odd (p + 2 + h + 1) ↔ Odd (p + h + 1) := by
    intro h
    rw [show p + 2 + h + 1 = (p + h + 1) + 2 by ring, odd_add_two_iff]
  simp only [this]

lemma good_iff_site (q : DyckWord) :
    (¬ HasAscentOfLengthOne q ∧ ¬ HasDescentOfLengthOne q ∧ ¬ HasPeakAtEvenLevel q) ↔
      Good 0 false false q.toList := by
  unfold HasAscentOfLengthOne HasDescentOfLengthOne HasPeakAtEvenLevel Good F
  constructor
  · rintro ⟨h1, h2, h3⟩ u b v huv
    refine ⟨fun hb => ⟨?_, fun hv => ?_⟩, fun hb => ?_⟩
    · subst hb
      by_contra hc
      exact h1 ⟨u, v, huv, fun h => hc (Or.inl (Or.inl h)), fun h => hc (Or.inr h)⟩
    · subst hb
      obtain ⟨v', rfl⟩ : ∃ v', v = D :: v' := by
        cases v with
        | nil => simp at hv
        | cons z v' => simp at hv; exact ⟨v', by rw [hv]⟩
      have : ¬ Even (height (u ++ [U])) := fun he => h3 ⟨u, v', huv, he⟩
      rw [Int.not_even_iff_odd, height_append] at this
      simpa [height] using this
    · subst hb
      by_contra hc
      exact h2 ⟨u, v, huv, fun h => hc (Or.inl (Or.inl h)), fun h => hc (Or.inl (Or.inr h))⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u, v, huv, hu, hv⟩
      have := ((h u U v huv).1 rfl).1
      simp_all
    · rintro ⟨u, v, huv, hu, hv⟩
      have := (h u D v huv).2 rfl
      simp_all
    · rintro ⟨u, v, huv, he⟩
      have := ((h u U (D :: v) huv).1 rfl).2 rfl
      rw [height_append] at he
      rw [← Int.not_even_iff_odd] at this
      simp_all [height]

lemma height_eq_count (l : List DyckStep) : height l = (l.count U : ℤ) - l.count D := by
  induction l with
  | nil => simp [height]
  | cons b l ih =>
    rw [height_cons, ih]
    cases b <;> simp [List.count_cons] <;> ring

lemma height_dyck (q : DyckWord) : height q.toList = 0 := by
  rw [height_eq_count, q.count_U_eq_count_D]; ring

lemma head?_dyck (q : DyckWord) (hq : q ≠ 0) : q.toList.head? = some U := by
  have hne : q.toList ≠ [] := DyckWord.toList_ne_nil.mpr hq
  rw [List.head?_eq_some_head hne, DyckWord.head_eq_U]

lemma getLast?_dyck (q : DyckWord) (hq : q ≠ 0) : q.toList.getLast? = some D := by
  have hne : q.toList ≠ [] := DyckWord.toList_ne_nil.mpr hq
  rw [List.getLast?_eq_some_getLast hne, DyckWord.getLast_eq_D]

lemma nest_toList (q : DyckWord) : q.nest.toList = [U] ++ q.toList ++ [D] := rfl

lemma add_toList (q r : DyckWord) : (q + r).toList = q.toList ++ r.toList := rfl

lemma semilength_eq_zero (q : DyckWord) : q.semilength = 0 ↔ q = 0 := by
  constructor
  · intro h
    have := q.two_mul_semilength_eq_length
    rw [h, mul_zero, eq_comm, List.length_eq_zero_iff] at this
    exact DyckWord.toList_eq_nil.mp this
  · rintro rfl; rfl

open Classical

noncomputable def DW (n : ℕ) : Finset DyckWord :=
  (Finset.univ : Finset {q : DyckWord // q.semilength = n}).map (Function.Embedding.subtype _)

lemma mem_DW (n : ℕ) (q : DyckWord) : q ∈ DW n ↔ q.semilength = n := by simp [DW]

lemma DW_zero : DW 0 = {0} := by
  ext q; simp [mem_DW, semilength_eq_zero]

noncomputable def cnt (p : ℤ) (s e : Bool) (n : ℕ) : ℕ :=
  ((DW n).filter (fun q => Good p s e q.toList)).card

noncomputable def prc (p : ℤ) (s e : Bool) (n : ℕ) : ℕ :=
  ((DW n).filter (fun q => Good p s e q.nest.toList)).card

lemma a_eq (n : ℕ) : a n = cnt 0 false false n := by
  unfold a cnt
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun q => by
    simp only [Finset.mem_filter, mem_DW, ← good_iff_site])

lemma zero_toList : (0 : DyckWord).toList = [] := rfl

lemma cnt_zero (p : ℤ) (s e : Bool) : cnt p s e 0 = 1 := by
  simp [cnt, DW_zero, Finset.filter_singleton, zero_toList, good_nil]

lemma prc_eq (p : ℤ) (s e : Bool) (n : ℕ) :
    prc p s e n = if n = 0 then (if s = true ∧ e = true ∧ Odd (p + 1) then 1 else 0)
      else cnt (p + 1) true true n := by
  split_ifs with hn h h
  · subst hn
    have : (0 : DyckWord).nest.toList = [U, D] := rfl
    simp [prc, DW_zero, Finset.filter_singleton, this, good_UD, h]
  · subst hn
    have : (0 : DyckWord).nest.toList = [U, D] := rfl
    simp only [prc, DW_zero, Finset.filter_singleton, this, good_UD]
    rw [if_neg h]; rfl
  · unfold prc cnt
    congr 1
    apply Finset.filter_congr
    intro q hq
    rw [mem_DW] at hq
    have hq0 : q ≠ 0 := by rintro rfl; exact hn hq.symm
    rw [nest_toList]
    exact good_nest _ _ _ _ (head?_dyck q hq0) (getLast?_dyck q hq0)

def cond (p : ℤ) (s e : Bool) (x : DyckWord × DyckWord) : Prop :=
  if x.2 = 0 then Good p s e x.1.nest.toList
  else (Good p s false x.1.nest.toList ∧ Good p false e x.2.toList)

lemma good_split (p : ℤ) (s e : Bool) (q r : DyckWord) :
    Good p s e (q.nest + r).toList ↔ cond p s e (q, r) := by
  unfold cond
  split_ifs with hr
  · simp only at hr
    subst hr; rw [add_zero]
  · rw [add_toList]
    apply good_append
    · rw [nest_toList, show [U] ++ q.toList ++ [D] = (U :: q.toList) ++ [D] from rfl]
      exact List.getLast?_concat
    · exact head?_dyck r hr
    · exact height_dyck _

noncomputable def PS (n : ℕ) : Finset (DyckWord × DyckWord) :=
  (Finset.HasAntidiagonal.antidiagonal n).biUnion (fun ij => DW ij.1 ×ˢ DW ij.2)

lemma mem_PS (n : ℕ) (x : DyckWord × DyckWord) :
    x ∈ PS n ↔ x.1.semilength + x.2.semilength = n := by
  simp [PS, mem_DW]

lemma cnt_succ_PS (p : ℤ) (s e : Bool) (n : ℕ) :
    cnt p s e (n + 1) = ((PS n).filter (cond p s e)).card := by
  unfold cnt
  apply Finset.card_nbij' (fun q => (q.insidePart, q.outsidePart)) (fun x => x.1.nest + x.2)
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, mem_DW] at hq
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    simp only [Finset.mem_coe, Finset.mem_filter, mem_PS]
    refine ⟨?_, ?_⟩
    · have := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hq0
      omega
    · rw [← good_split, DyckWord.nest_insidePart_add_outsidePart hq0]
      exact hq.2
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, mem_PS] at hx
    simp only [Finset.mem_coe, Finset.mem_filter, mem_DW]
    refine ⟨?_, ?_⟩
    · rw [DyckWord.semilength_add, DyckWord.semilength_nest]; omega
    · rw [good_split]; exact hx.2
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, mem_DW] at hq
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    exact DyckWord.nest_insidePart_add_outsidePart hq0
  · intro x hx
    have h0 : x.1.nest ≠ 0 := DyckWord.nest_ne_zero
    simp only
    rw [DyckWord.insidePart_add h0, DyckWord.outsidePart_add h0, DyckWord.insidePart_nest,
      DyckWord.outsidePart_nest, zero_add]

lemma PS_card (p : ℤ) (s e : Bool) (n : ℕ) :
    ((PS n).filter (cond p s e)).card =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, ((DW ij.1 ×ˢ DW ij.2).filter (cond p s e)).card := by
  unfold PS
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  intro ij hij kl hkl hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_filter, Finset.mem_product, mem_DW] at hx1 hx2
  apply hne
  exact Prod.ext (hx1.1.1.symm.trans hx2.1.1) (hx1.1.2.symm.trans hx2.1.2)

lemma fiber_card (p : ℤ) (s e : Bool) (i j : ℕ) :
    ((DW i ×ˢ DW j).filter (cond p s e)).card =
      if j = 0 then prc p s e i else prc p s false i * cnt p false e j := by
  split_ifs with hj
  · subst hj
    rw [DW_zero]
    have : (DW i ×ˢ {0}).filter (cond p s e) =
        ((DW i).filter (fun q => Good p s e q.nest.toList)) ×ˢ
          (({0} : Finset DyckWord).filter (fun _ => True)) := by
      rw [← Finset.filter_product]
      apply Finset.filter_congr
      intro x hx
      simp only [Finset.mem_product, Finset.mem_singleton] at hx
      simp [cond, hx.2]
    rw [this, Finset.card_product]
    simp [prc]
  · have : (DW i ×ˢ DW j).filter (cond p s e) =
        ((DW i).filter (fun q => Good p s false q.nest.toList)) ×ˢ
          ((DW j).filter (fun r => Good p false e r.toList)) := by
      rw [← Finset.filter_product]
      apply Finset.filter_congr
      intro x hx
      simp only [Finset.mem_product, mem_DW] at hx
      have hx2 : x.2 ≠ 0 := by
        intro h; rw [h] at hx; exact hj (hx.2.symm.trans rfl)
      simp [cond, hx2]
    rw [this, Finset.card_product]
    rfl

lemma cnt_succ (p : ℤ) (s e : Bool) (n : ℕ) :
    cnt p s e (n + 1) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      (if ij.2 = 0 then prc p s e ij.1 else prc p s false ij.1 * cnt p false e ij.2) := by
  rw [cnt_succ_PS, PS_card]
  exact Finset.sum_congr rfl (fun ij _ => fiber_card p s e ij.1 ij.2)

lemma cnt_add_two (p : ℤ) (s e : Bool) (n : ℕ) : cnt (p + 2) s e n = cnt p s e n := by
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro q _
  exact good_add_two p s e q.toList

open PowerSeries

noncomputable def Cs (p : ℤ) (s e : Bool) : PowerSeries ℚ := PowerSeries.mk (fun n => (cnt p s e n : ℚ))

noncomputable def Ps (p : ℤ) (s e : Bool) : PowerSeries ℚ := PowerSeries.mk (fun n => (prc p s e n : ℚ))

lemma Cs_eq (p : ℤ) (s e : Bool) :
    Cs p s e = 1 + X * (Ps p s e * 1 + Ps p s false * (Cs p false e - 1)) := by
  ext n
  cases n with
  | zero => simp [Cs, cnt_zero]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add, map_add,
      coeff_mul, coeff_mul, ← Finset.sum_add_distrib]
    simp only [Cs, coeff_mk, cnt_succ, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro ij _
    by_cases hj : ij.2 = 0
    · simp [hj, Ps, coeff_one, cnt_zero]
    · simp [hj, Ps, coeff_one]

lemma Ps_eq (p : ℤ) (s e : Bool) :
    Ps p s e = PowerSeries.C (if s = true ∧ e = true ∧ Odd (p + 1) then (1 : ℚ) else 0) +
      (Cs (p + 1) true true - 1) := by
  ext n
  cases n with
  | zero =>
    simp only [Ps, coeff_mk, prc_eq, if_pos rfl, map_add, coeff_C, map_sub, coeff_one,
      Cs, cnt_zero]
    split_ifs <;> simp
  | succ n =>
    simp only [Ps, Cs, prc_eq, map_add, map_sub, coeff_mk, coeff_one, coeff_C]
    split_ifs <;> simp_all

lemma Cs_two : Cs (1 + 1) true true = Cs 0 true true := by
  unfold Cs
  congr 1
  funext n
  have := cnt_add_two 0 true true n
  norm_num at this ⊢
  rw [this]

lemma Cs_quadratic :
    X * (1 + X) * (Cs 0 false false) ^ 2 -
        (1 + PowerSeries.C 2 * X - X ^ 3) * (Cs 0 false false) +
        (1 + X - X ^ 2) = 0 := by
  have hA := Cs_eq 0 false false
  have hB := Cs_eq 0 false true
  have hE := Cs_eq 0 true true
  have hK := Cs_eq 1 true true
  have hT := Cs_eq 1 false true
  simp only [Ps_eq, Cs_two] at hA hB hE hK hT
  have o1 : Odd (1 : ℤ) := by decide
  have o2 : ¬ Odd ((1 : ℤ) + 1) := by decide
  simp only [o1, o2, Bool.false_eq_true, false_and, and_false, and_self, if_false, if_true,
    map_zero, map_one, zero_add] at hA hB hE hK hT
  set A := Cs 0 false false
  set B := Cs 0 false true
  set E := Cs 0 true true
  set K := Cs 1 true true
  set T := Cs 1 false true
  have hKT : K = T := by rw [hK, ← hT]
  have hne : (1 - X * (K - 1) : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    simp at this
  have hAB : A = B := by
    have h : (A - B) * (1 - X * (K - 1)) = 0 := by linear_combination hA - hB
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hne)
  rw [← hAB] at hE
  have h2 : (PowerSeries.C (2 : ℚ)) = 2 := map_ofNat _ 2
  rw [h2]
  rw [← hKT] at hT
  linear_combination (-(1 + X - X ^ 2 - X * A) + A * K * X ^ 2) * hA + (-(X * A)) * hT -
    (X ^ 2 * A * K) * hE

end DyckPart

/-- Part (ii): the power series of the Dyck path counts equals Bala's series. -/
theorem dyck_part : PowerSeries.mk (fun n => (a n : ℚ)) = 1 + PowerSeries.X ^ 3 * balaExp := by
  have h : PowerSeries.mk (fun n => (a n : ℚ)) = DyckPart.Cs 0 false false := by
    ext n
    simp [DyckPart.Cs, DyckPart.a_eq]
  rw [h]
  apply main_proof
  · simp [DyckPart.Cs, DyckPart.cnt_zero]
  · exact DyckPart.Cs_quadratic

end OMA.S_oeis_a167638_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a167638_c2.main :=
  ⟨OMA.S_oeis_a167638_c2.main_proof, OMA.S_oeis_a167638_c2.dyck_part⟩
