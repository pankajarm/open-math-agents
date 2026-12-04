import OMAStatements.S_oeis_a322048
import Mathlib

namespace OMA.W290.A322048
open PowerSeries

theorem aux : PowerSeries.mk OMA.S_oeis_a322048.a * ((1 - X) * (1 - 2 * X)) =
      (X * (6 * X ^ 4 + 2 * X ^ 2 + 2 * X + 1) : PowerSeries ℤ) := by
  have h1 : ((1 - X) * (1 - 2 * X) : PowerSeries ℤ) = 1 - C 3 * X ^ 1 + C 2 * X ^ 2 := by
    rw [map_ofNat C 3, map_ofNat C 2]; ring
  have h2 : (X * (6 * X ^ 4 + 2 * X ^ 2 + 2 * X + 1) : PowerSeries ℤ)
      = X ^ 1 + C 2 * X ^ 2 + C 2 * X ^ 3 + C 6 * X ^ 5 := by
    rw [map_ofNat C 6, map_ofNat C 2]; ring
  rw [h1, h2]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, mul_left_comm _ (C _),
    coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_C]
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> simp [OMA.S_oeis_a322048.a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have r1 : OMA.S_oeis_a322048.a (m + 6) = 2 * OMA.S_oeis_a322048.a (m + 5) + 11 := rfl
    have r2 : OMA.S_oeis_a322048.a (m + 5) = 2 * OMA.S_oeis_a322048.a (m + 4) + 11 := rfl
    simp only [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega]
    split_ifs <;> first | contradiction | omega

end OMA.W290.A322048

theorem OMA.solution : type_of% @OMA.S_oeis_a322048.main := OMA.W290.A322048.aux
