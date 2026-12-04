import OMAStatements.S_oeis_a299286
import Mathlib

namespace OMA.W291.A299286
open PowerSeries

theorem key_coeff (f : ℕ → ℤ) (c : ℤ) (i n : ℕ) :
    coeff n (mk f * (C c * X ^ i)) = if i ≤ n then c * f (n - i) else 0 := by
  rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  split_ifs <;> simp

theorem aux : PowerSeries.mk OMA.S_oeis_a299286.a * ((1 - X) ^ 4 * (1 + X) * (1 + X ^ 2)) =
    (1 + 8 * X + 14 * X ^ 2 + 17 * X ^ 3 + 14 * X ^ 4 + 8 * X ^ 5 + X ^ 6 : PowerSeries ℤ) := by
  have hD : ((1 - X) ^ 4 * (1 + X) * (1 + X ^ 2) : PowerSeries ℤ) =
      C 1 * X ^ 0 + C (-3) * X ^ 1 + C 3 * X ^ 2 + C (-1) * X ^ 3 + C (-1) * X ^ 4
        + C 3 * X ^ 5 + C (-3) * X ^ 6 + C 1 * X ^ 7 := by
    simp only [map_neg, map_one, neg_mul, one_mul, pow_zero, pow_one]
    rw [show (C (3:ℤ) : PowerSeries ℤ) = 3 from rfl]
    ring
  have hP : (1 + 8 * X + 14 * X ^ 2 + 17 * X ^ 3 + 14 * X ^ 4 + 8 * X ^ 5 + X ^ 6 : PowerSeries ℤ) =
      C 1 * X ^ 0 + C 8 * X ^ 1 + C 14 * X ^ 2 + C 17 * X ^ 3 + C 14 * X ^ 4
        + C 8 * X ^ 5 + C 1 * X ^ 6 := by
    simp only [map_one, one_mul, pow_zero, pow_one]
    rw [show (C (8:ℤ) : PowerSeries ℤ) = 8 from rfl, show (C (14:ℤ) : PowerSeries ℤ) = 14 from rfl,
      show (C (17:ℤ) : PowerSeries ℤ) = 17 from rfl]
  rw [hD, hP]
  ext n
  simp only [mul_add, map_add, key_coeff, coeff_C_mul_X_pow]
  rcases Nat.lt_or_ge n 7 with h | h
  · interval_cases n <;> simp [OMA.S_oeis_a299286.a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have e : ∀ k, k ≤ 7 → m + 7 - k = m + (7 - k) := fun k hk => by omega
    simp only [show ∀ k, k ≤ 7 → k ≤ m + 7 from fun k hk => by omega, if_true, Nat.reduceLeDiff,
      le_refl, Nat.zero_le]
    simp [OMA.S_oeis_a299286.a, e]
    ring
end OMA.W291.A299286
theorem OMA.solution : type_of% @OMA.S_oeis_a299286.main := OMA.W291.A299286.aux
