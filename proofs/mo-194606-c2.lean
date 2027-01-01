import OMAStatements.S_mo_194606_c2
import Mathlib

namespace MO194606C2

theorem nth12 : Nat.nth Nat.Prime 12 = 41 := by
  have h : Nat.count Nat.Prime 41 = 12 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)

theorem card_primes (n : ℕ) :
    (Finset.filter Nat.Prime (Finset.range (Nat.nth Nat.Prime n + 1))).card = n + 1 := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_succ,
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  simp [Nat.prime_nth_prime n]

theorem two_pow_le (n : ℕ) : 2 ^ (n + 1) ≤ primorial (Nat.nth Nat.Prime n) := by
  unfold primorial
  rw [← card_primes n, ← Finset.prod_const]
  apply Finset.prod_le_prod' 
  intro p hp
  exact (Finset.mem_filter.1 hp).2.two_le

end MO194606C2

theorem OMA.solution : type_of% @OMA.S_mo_194606_c2.main := by
  refine ⟨?_, ?_⟩
  · rw [show 13 - 1 = 12 from rfl, MO194606C2.nth12]
    decide
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hpos : primorial (Nat.nth Nat.Prime k) ≠ 0 := (primorial_pos _).ne'
    refine ⟨?_, ?_⟩
    · exact Nat.le_log_of_pow_le (by norm_num) (MO194606C2.two_pow_le k)
    · calc Nat.log 2 (primorial (Nat.nth Nat.Prime k))
          ≤ Nat.log 2 (4 ^ Nat.nth Nat.Prime k) := Nat.log_mono_right (primorial_le_four_pow _)
        _ = 2 * Nat.nth Nat.Prime k := by
          rw [show (4:ℕ) = 2 ^ 2 from rfl, ← pow_mul, Nat.log_pow (by norm_num)]
