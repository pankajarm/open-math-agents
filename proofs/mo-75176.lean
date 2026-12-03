import OMAStatements.S_mo_75176
import Mathlib

theorem OMA.S_mo_75176.aux_b (n k : ℕ) : n.choose k * 2 ^ k ≤ 3 ^ n := by
  by_cases hk : k ≤ n
  · rw [show (3:ℕ) = 2 + 1 by rfl, add_pow]
    simp only [one_pow, mul_one]
    have := Finset.single_le_sum (f := fun m => 2 ^ m * n.choose m)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega : k < n + 1))
    simpa [mul_comm] using this
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem OMA.solution : type_of% @OMA.S_mo_75176.main := by
  intro m n _ _
  unfold OMA.S_mo_75176.hyper3F2
  calc (Finset.range (min m n + 1)).sum
        (fun k => Nat.choose m k * Nat.choose n k * Nat.choose (2 * k) k)
      ≤ (Finset.range (min m n + 1)).sum (fun k => (Nat.choose m k * 2 ^ k) * 3 ^ n) := by
        apply Finset.sum_le_sum
        intro k _
        have h1 : Nat.choose (2 * k) k ≤ 2 ^ k * 2 ^ k := by
          rw [← pow_add, show k + k = 2 * k by ring]; exact Nat.choose_le_two_pow _ _
        have h2 := OMA.S_mo_75176.aux_b n k
        calc Nat.choose m k * Nat.choose n k * Nat.choose (2 * k) k
            ≤ Nat.choose m k * Nat.choose n k * (2 ^ k * 2 ^ k) := by gcongr
          _ = (Nat.choose m k * 2 ^ k) * (Nat.choose n k * 2 ^ k) := by ring
          _ ≤ (Nat.choose m k * 2 ^ k) * 3 ^ n := by gcongr
    _ ≤ (Finset.range (m + 1)).sum (fun k => (Nat.choose m k * 2 ^ k) * 3 ^ n) := by
        apply Finset.sum_le_sum_of_subset
        intro x hx; simp only [Finset.mem_range] at *; omega
    _ = 3 ^ (m + n) := by
        rw [← Finset.sum_mul, pow_add]
        congr 1
        rw [show (3:ℕ) = 2 + 1 by rfl, add_pow]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [mul_comm]
