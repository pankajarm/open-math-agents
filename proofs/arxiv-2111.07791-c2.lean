import OMAStatements.S_arxiv_2111_07791_c2
import Mathlib

namespace C2Proof_2111_07791

open OMA.S_arxiv_2111_07791_c2

lemma rad_mul_le {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : rad (x * y) ≤ rad x * rad y := by
  unfold rad
  rw [Nat.primeFactors_mul hx hy, ← Finset.prod_union_inter]
  have h1 : 1 ≤ ∏ p ∈ x.primeFactors ∩ y.primeFactors, p := by
    apply Finset.one_le_prod'
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_inter_left hp)).one_lt.le
  calc ∏ p ∈ x.primeFactors ∪ y.primeFactors, p
      = (∏ p ∈ x.primeFactors ∪ y.primeFactors, p) * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h1

lemma rad_le {m : ℕ} (hm : 0 < m) : rad m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

lemma rad_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) : rad (p ^ k) = p := by
  unfold rad
  rw [Nat.primeFactors_prime_pow hk hp, Finset.prod_singleton]

lemma three_pow (j : ℕ) : ∃ m, 0 < m ∧ 3 ^ (2 ^ (j + 1)) = 2 ^ (j + 3) * m + 1 := by
  induction j with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ j ih =>
    obtain ⟨m, hm, h⟩ := ih
    refine ⟨2 ^ (j + 2) * m ^ 2 + m, by positivity, ?_⟩
    rw [pow_succ 2 (j + 1), pow_mul, h]
    ring

end C2Proof_2111_07791

open C2Proof_2111_07791 OMA.S_arxiv_2111_07791_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_07791_c2.main := by
  intro K
  obtain ⟨m, hm, h⟩ := three_pow K
  refine ⟨1, 2 ^ (K + 3) * m, 3 ^ (2 ^ (K + 1)), by norm_num, by positivity, by omega,
    Nat.coprime_one_left _, ?_⟩
  have h2 : (2 : ℕ) ^ (K + 3) ≠ 0 := by positivity
  have h3 : (3 : ℕ) ^ (2 ^ (K + 1)) ≠ 0 := by positivity
  have hr : rad (1 * (2 ^ (K + 3) * m) * 3 ^ (2 ^ (K + 1))) ≤ 2 * m * 3 := by
    rw [one_mul]
    calc rad (2 ^ (K + 3) * m * 3 ^ (2 ^ (K + 1)))
        ≤ rad (2 ^ (K + 3) * m) * rad (3 ^ (2 ^ (K + 1))) :=
          rad_mul_le (mul_ne_zero h2 hm.ne') h3
      _ ≤ (rad (2 ^ (K + 3)) * rad m) * rad (3 ^ (2 ^ (K + 1))) :=
          Nat.mul_le_mul_right _ (rad_mul_le h2 hm.ne')
      _ ≤ (2 * m) * 3 := by
          rw [rad_prime_pow Nat.prime_two (by omega),
            rad_prime_pow Nat.prime_three (by positivity)]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (rad_le hm))
  have hK : 6 * K < 2 ^ (K + 3) := by
    have := Nat.lt_two_pow_self (n := K)
    rw [pow_add]; omega
  calc K * rad (1 * (2 ^ (K + 3) * m) * 3 ^ (2 ^ (K + 1)))
      ≤ K * (2 * m * 3) := Nat.mul_le_mul_left _ hr
    _ = (6 * K) * m := by ring
    _ < 2 ^ (K + 3) * m + 1 := by
        have := Nat.mul_le_mul_right m hK.le
        nlinarith
    _ = 3 ^ (2 ^ (K + 1)) := h.symm
