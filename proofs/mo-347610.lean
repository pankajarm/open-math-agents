import OMAStatements.S_mo_347610
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347610.main := by
  intro n
  have h3 : (3:ℕ) ^ n = ∑ k ∈ Finset.range (n + 1), 1 ^ k * 2 ^ (n - k) * Nat.choose n k := by
    rw [show (3:ℕ) = 1 + 2 from rfl, add_pow]
    simp only [Nat.cast_id]
  rw [h3, Finset.mul_sum]
  calc ∑ k ∈ Finset.range (n / 3 + 1), 2 ^ (n - n / 3) * Nat.choose n k
      ≤ ∑ k ∈ Finset.range (n / 3 + 1), 1 ^ k * 2 ^ (n - k) * Nat.choose n k := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_range] at hk
        rw [one_pow, one_mul]
        apply Nat.mul_le_mul_right
        apply Nat.pow_le_pow_right (by norm_num)
        omega
    _ ≤ ∑ k ∈ Finset.range (n + 1), 1 ^ k * 2 ^ (n - k) * Nat.choose n k := by
        apply Finset.sum_le_sum_of_subset
        intro k hk
        simp only [Finset.mem_range] at hk ⊢
        omega
