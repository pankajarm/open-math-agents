import OMAStatements.S_oeis_a182097
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a182097.main := by
  ext n
  rw [mul_sub, mul_sub, mul_one, map_sub, map_sub, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk, PowerSeries.coeff_one]
  match n with
  | 0 => simp [OMA.S_oeis_a182097.d]
  | 1 => simp [OMA.S_oeis_a182097.d]
  | 2 => simp [OMA.S_oeis_a182097.d]
  | n + 3 =>
    simp only [PowerSeries.coeff_mk, OMA.S_oeis_a182097.d]
    simp
