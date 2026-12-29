import OMAStatements.S_oeis_a003477_c2
import Mathlib

/-!
Proof outline. Write A and B for the two series, c = (1 - 2x)(1 + x^2), and P for the series
of partial sums of A, so that (1 - x) P = A. By definition A c (1 - x - 2x^3) = 1 and
B c (1 - x) = 1. Hence (A - B - 2 x^3 P) c (1 - x) = A c (1 - x - 2x^3) - 1 = 0, and
multiplying by B gives A = B + 2 x^3 P. The coefficient of x^n for n >= 3 is the claim.
-/

open private common firstFactor secondFactor firstSeries secondSeries from
  OMAStatements.S_oeis_a003477_c2

namespace OMA.P_oeis_a003477_c2

open OMA.S_oeis_a003477_c2
open PowerSeries Finset

/-- The series of partial sums of a. -/
noncomputable def P : PowerSeries ℤ := PowerSeries.mk fun n => ∑ j ∈ range (n + 1), a j

theorem hP : (1 - X) * P = firstSeries := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero =>
    simp [P, a]
  | succ m =>
    rw [mul_comm, coeff_succ_mul_X]
    simp only [P, coeff_mk]
    rw [sum_range_succ _ (m + 1)]
    unfold a
    ring

theorem hA : firstSeries * (common * firstFactor) = 1 := by
  unfold firstSeries
  rw [mul_comm]
  apply mul_invOfUnit
  simp [common, firstFactor]

theorem hB : secondSeries * (common * secondFactor) = 1 := by
  unfold secondSeries
  rw [mul_comm]
  apply mul_invOfUnit
  simp [common, secondFactor]

theorem key : firstSeries = secondSeries + C 2 * X ^ 3 * P := by
  have h : (firstSeries - secondSeries - C 2 * X ^ 3 * P) * (common * secondFactor) = 0 := by
    have e1 : firstFactor = (1 - X) - C 2 * X ^ 3 := by unfold firstFactor; ring
    have e2 : secondFactor = 1 - X := rfl
    have hA' := hA
    have hB' := hB
    rw [e1] at hA'
    rw [e2] at hB' ⊢
    linear_combination hA' - hB' - (C 2 * X ^ 3 * common) * hP
  have h2 : firstSeries - secondSeries - C 2 * X ^ 3 * P = 0 := by
    have := congrArg (fun t => t * secondSeries) h
    simp only [zero_mul] at this
    rw [mul_assoc, mul_comm (common * secondFactor), hB, mul_one] at this
    exact this
  linear_combination h2

theorem main' : ∀ n : ℕ, 4 ≤ n →
    a n = b n + 2 * (∑ j ∈ range (n - 2), a j) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h := congrArg (coeff (m + 3)) key
  rw [map_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul] at h
  simp only [P, coeff_mk] at h
  rw [show m + 3 - 2 = m + 1 by omega]
  unfold a b at *
  rw [h]

end OMA.P_oeis_a003477_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a003477_c2.main := OMA.P_oeis_a003477_c2.main'
