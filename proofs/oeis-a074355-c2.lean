import OMAStatements.S_oeis_a074355_c2
import Mathlib

namespace OMA.P_oeis_a074355_c2
open OMA.S_oeis_a074355_c2 PowerSeries

/-- constant coefficient of nu(n) -/
noncomputable def c (n : ℕ) : ℤ := (nu 1 3 n).coeff 0

lemma S0 (n : ℕ) : (∑ i ∈ Finset.range (n + 1), (Polynomial.X : Polynomial ℤ) ^ i).coeff 0 = 1 := by
  simp [Polynomial.coeff_X_pow]

lemma S1 (n : ℕ) : (∑ i ∈ Finset.range (n + 1), (Polynomial.X : Polynomial ℤ) ^ i).coeff 1
    = if n = 0 then 0 else 1 := by
  simp [Polynomial.coeff_X_pow]
  rcases n with _ | n <;> simp

lemma c0 : c 0 = 1 := by simp [c, nu]
lemma c1 : c 1 = 1 := by simp [c, nu]
lemma c_rec (n : ℕ) : c (n + 2) = c (n + 1) + 3 * c n := by
  unfold c
  rw [nu]
  simp only [map_one, one_mul, Polynomial.coeff_add, mul_assoc]
  rw [show (Polynomial.C (3 : ℤ)) = 3 by simp, Polynomial.coeff_ofNat_mul,
    Polynomial.mul_coeff_zero, S0]
  simp

lemma a0 : a 0 = 0 := by simp [a, nu, Polynomial.coeff_one]
lemma a1 : a 1 = 0 := by simp [a, nu, Polynomial.coeff_one]
lemma a_rec (n : ℕ) : a (n + 2) = a (n + 1) + 3 * a n + 3 * (if n = 0 then 0 else c n) := by
  unfold a c
  rw [nu]
  simp only [map_one, one_mul, Polynomial.coeff_add, mul_assoc]
  rw [show (Polynomial.C (3 : ℤ)) = 3 by simp, Polynomial.coeff_ofNat_mul,
    Polynomial.mul_coeff_one, S0, S1]
  split_ifs <;> ring

lemma hc : PowerSeries.mk c * (C (1 : ℤ) * X ^ 0 - C (1 : ℤ) * X ^ 1 - C (3 : ℤ) * X ^ 2)
    = C (1 : ℤ) * X ^ 0 := by
  rw [mul_sub, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases n with _ | _ | m
  · simp [c0]
  · simp [c0, c1]
  · have := c_rec m
    simp
    linarith

lemma ha : PowerSeries.mk a * (C (1 : ℤ) * X ^ 0 - C (1 : ℤ) * X ^ 1 - C (3 : ℤ) * X ^ 2)
    = C (3 : ℤ) * (PowerSeries.mk c * X ^ 2) - C (3 : ℤ) * X ^ 2 := by
  rw [mul_sub, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases n with _ | _ | m
  · simp [a0]
  · simp [a0, a1]
  · have := a_rec m
    rcases m with _ | m
    · simp [c0] at this ⊢
      linarith
    · simp at this ⊢
      linarith

theorem main' :
    PowerSeries.mk a * (1 - (PowerSeries.X : PowerSeries ℤ) - 3 * PowerSeries.X ^ 2) ^ 2 =
      9 * PowerSeries.X ^ 4 + 3 * PowerSeries.X ^ 3 := by
  have hD : (1 - (PowerSeries.X : PowerSeries ℤ) - 3 * PowerSeries.X ^ 2)
      = C (1 : ℤ) * X ^ 0 - C (1 : ℤ) * X ^ 1 - C (3 : ℤ) * X ^ 2 := by
    simp only [map_one, map_ofNat]; ring
  have h1 := hc
  have h2 := ha
  rw [← hD] at h1 h2
  simp only [map_one, map_ofNat, pow_zero, mul_one] at h1 h2
  calc PowerSeries.mk a * (1 - X - 3 * X ^ 2) ^ 2
      = (PowerSeries.mk a * (1 - X - 3 * X ^ 2)) * (1 - X - 3 * X ^ 2) := by ring
    _ = (3 * (PowerSeries.mk c * X ^ 2) - 3 * X ^ 2) * (1 - X - 3 * X ^ 2) := by rw [h2]
    _ = 3 * X ^ 2 * (PowerSeries.mk c * (1 - X - 3 * X ^ 2)) - 3 * X ^ 2 * (1 - X - 3 * X ^ 2) := by ring
    _ = 9 * X ^ 4 + 3 * X ^ 3 := by rw [h1]; ring

end OMA.P_oeis_a074355_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a074355_c2.main :=
  OMA.P_oeis_a074355_c2.main'
