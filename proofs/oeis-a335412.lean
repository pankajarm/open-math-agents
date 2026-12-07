import OMAStatements.S_oeis_a335412
import Mathlib

namespace OMA.W290.A335412
open PowerSeries

theorem aux : PowerSeries.mk OMA.S_oeis_a335412.a * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) = (3 * X * (1 + 3 * X + 8 * X ^ 2 + 2 * X ^ 3 + 14 * X ^ 4 + 2 * X ^ 5 + 14 * X ^ 6 + 2 * X ^ 7 + 14 * X ^ 8 - 10 * X ^ 9 + 25 * X ^ 10 + 11 * X ^ 11 - 6 * X ^ 12) : PowerSeries ℤ) := by
  have h1 : ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : PowerSeries ℤ)
      = 1 - X ^ 1 - X ^ 2 + X ^ 3 - X ^ 10 + X ^ 11 + X ^ 12 - X ^ 13 := by ring
  have h2 : (3 * X * (1 + 3 * X + 8 * X ^ 2 + 2 * X ^ 3 + 14 * X ^ 4 + 2 * X ^ 5 + 14 * X ^ 6 + 2 * X ^ 7 + 14 * X ^ 8 - 10 * X ^ 9 + 25 * X ^ 10 + 11 * X ^ 11 - 6 * X ^ 12) : PowerSeries ℤ)
      = C 3 * X ^ 1 + C 9 * X ^ 2 + C 24 * X ^ 3 + C 6 * X ^ 4 + C 42 * X ^ 5 + C 6 * X ^ 6 + C 42 * X ^ 7 + C 6 * X ^ 8 + C 42 * X ^ 9 - C 30 * X ^ 10 + C 75 * X ^ 11 + C 33 * X ^ 12 - C 18 * X ^ 13 := by
    rw [map_ofNat C 3,map_ofNat C 6,map_ofNat C 9,map_ofNat C 18,map_ofNat C 24,map_ofNat C 30,map_ofNat C 33,map_ofNat C 42,map_ofNat C 75]; ring
  rw [h1, h2]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub,
    coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_C]
  rcases Nat.lt_or_ge n 14 with h | h
  · interval_cases n <;> simp [OMA.S_oeis_a335412.a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    have r1 : OMA.S_oeis_a335412.a (m + 14) = OMA.S_oeis_a335412.a (m + 13) + OMA.S_oeis_a335412.a (m + 12) - OMA.S_oeis_a335412.a (m + 11) + OMA.S_oeis_a335412.a (m + 4) - OMA.S_oeis_a335412.a (m + 3) - OMA.S_oeis_a335412.a (m + 2) + OMA.S_oeis_a335412.a (m + 1) := rfl
    generalize OMA.S_oeis_a335412.a = f at r1 ⊢
    simp only [Nat.reduceSubDiff, Nat.reduceLeDiff, le_add_iff_nonneg_left, zero_le, if_true]
    split_ifs <;> first | contradiction | omega

end OMA.W290.A335412

theorem OMA.solution : type_of% @OMA.S_oeis_a335412.main := OMA.W290.A335412.aux
