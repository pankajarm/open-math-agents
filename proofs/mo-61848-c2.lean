import OMAStatements.S_mo_61848_c2
import Mathlib

namespace W14S
open Finset

/-- `1 + x + ... + x^n`. -/
def G (x n : ℕ) : ℕ := ∑ k ∈ range (n + 1), x ^ k

lemma sigma_eq {p : ℕ} (hp : p.Prime) (n : ℕ) : ArithmeticFunction.sigma 1 (p ^ n) = G p n := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, G]

lemma G_lt {p q n m : ℕ} (hpq : p < q) (hnm : n ≤ m) (hm : 1 ≤ m) : G p n < G q m := by
  calc G p n ≤ G p m := Finset.sum_le_sum_of_subset (by
        intro k hk; rw [mem_range] at *; omega)
    _ < G q m := Finset.sum_lt_sum (fun k _ => Nat.pow_le_pow_left hpq.le k)
        ⟨1, by rw [mem_range]; omega, by simpa using hpq⟩

lemma G_mono {p n m : ℕ} (hp : 0 < p) (hnm : n < m) : G p n < G p m := by
  refine Finset.sum_lt_sum_of_subset (i := m) ?_ ?_ ?_ (pow_pos hp m) (fun _ _ _ => Nat.zero_le _)
  · intro k hk; rw [mem_range] at *; omega
  · rw [mem_range]; omega
  · rw [mem_range]; omega

lemma G_parity {p : ℕ} (hp : p % 2 = 1) (n : ℕ) : G p n % 2 = (n + 1) % 2 := by
  induction n with
  | zero => simp [G]
  | succ n ih =>
    have h : G p (n + 1) = G p n + p ^ (n + 1) := by rw [G, sum_range_succ, ← G]
    have h2 : p ^ (n + 1) % 2 = 1 := by rw [Nat.pow_mod, hp]; simp
    omega

lemma G_mod (p n : ℕ) (hn : 1 ≤ n) : p ∣ G p n - 1 := by
  have h : G p n = (∑ k ∈ range n, p ^ k) * p + 1 := by
    rw [G, sum_range_succ', pow_zero, sum_mul]
    simp only [pow_succ]
  rw [h, Nat.add_sub_cancel]
  exact dvd_mul_left _ _

/-- No solution with exponents `(4, 2)`: `(2q+1)^2` lies strictly between two consecutive squares. -/
lemma no42 {p q : ℕ} (hp : 3 ≤ p) : G p 4 ≠ G q 2 := by
  intro h
  simp only [G, sum_range_succ, range_zero, sum_empty] at h
  have h1 : (2 * q + 1) ^ 2 = 4 * p ^ 4 + 4 * p ^ 3 + 4 * p ^ 2 + 4 * p + 1 := by nlinarith
  have h2 : 2 * p ^ 2 + p < 2 * q + 1 := by
    apply lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _); rw [h1]; nlinarith
  have h3 : 2 * q + 1 < 2 * p ^ 2 + p + 1 := by
    apply lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _); rw [h1]; nlinarith
  omega

/-- No solution with exponents `(6, 2)`, by the same method. -/
lemma no62 {p q : ℕ} (hp : 3 ≤ p) : G p 6 ≠ G q 2 := by
  intro h
  simp only [G, sum_range_succ, range_zero, sum_empty] at h
  have h1 : (8 * (2 * q + 1)) ^ 2 =
      256 * (p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p) + 64 := by nlinarith
  rcases Nat.lt_or_ge p 7 with h7 | h7
  · have hq : q < 300 := by
      by_contra hq
      push Not at hq
      have : p ≤ 6 := by omega
      have a2 := Nat.pow_le_pow_left this 2
      have a3 := Nat.pow_le_pow_left this 3
      have a4 := Nat.pow_le_pow_left this 4
      have a5 := Nat.pow_le_pow_left this 5
      have a6 := Nat.pow_le_pow_left this 6
      nlinarith
    clear h1
    interval_cases p <;> norm_num at h <;> (have : q * q + q = q * (q + 1) := by ring) <;>
      (revert h; clear this; revert q; decide +kernel)
  · have h2 : 16 * p ^ 3 + 8 * p ^ 2 + 6 * p + 5 < 8 * (2 * q + 1) := by
      apply lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _); rw [h1]; ring_nf; nlinarith
    have h3 : 8 * (2 * q + 1) < 16 * p ^ 3 + 8 * p ^ 2 + 6 * p + 6 := by
      apply lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _); rw [h1]
      have e1 : 7 * p ^ 2 ≤ p ^ 3 := by rw [pow_succ p 2, mul_comm]; exact Nat.mul_le_mul_left _ h7
      have e2 : 7 * p ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ h7
      have e3 : (16 * p ^ 3 + 8 * p ^ 2 + 6 * p + 6) ^ 2 = 256 * p ^ 6 + 256 * p ^ 5 + 256 * p ^ 4 +
        288 * p ^ 3 + 132 * p ^ 2 + 72 * p + 36 := by ring
      rw [e3]; linarith
    omega

end W14S

open W14S in
theorem OMA.solution : type_of% @OMA.S_mo_61848_c2.main := by
  refine ⟨fun p q n m hp hq hp2 hq2 hn hm h => ?_, ?_, ?_⟩
  · rw [sigma_eq hp, sigma_eq hq] at h
    have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
    have hpar : n % 2 = m % 2 := by
      have h1 := G_parity hpo n
      have h2 := G_parity hqo m
      omega
    refine ⟨hpar, ⟨?_, ?_⟩, fun hpq => ?_⟩
    · rintro rfl
      rcases lt_trichotomy n m with h1 | h1 | h1
      · exact absurd h (G_mono hp.pos h1).ne
      · exact h1
      · exact absurd h (G_mono hp.pos h1).ne'
    · rintro rfl
      rcases lt_trichotomy p q with h1 | h1 | h1
      · exact absurd h (G_lt h1 le_rfl hn).ne
      · exact h1
      · exact absurd h (G_lt h1 le_rfl hn).ne'
    · have h1 : m < n := by
        by_contra hc
        exact absurd h (G_lt hpq (not_lt.1 hc) hm).ne
      have h2 : m ≠ 1 := by
        rintro rfl
        have h3 := G_mod p n hn
        have h4 : G q 1 = q + 1 := by simp [G, Finset.sum_range_succ, add_comm]
        rw [h, h4, Nat.add_sub_cancel] at h3
        exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).1 h3)
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      refine ⟨by omega, by omega, ?_⟩
      rintro rfl
      have h4 : n ≠ 4 := by rintro rfl; exact no42 hp3 h
      have h6 : n ≠ 6 := by rintro rfl; exact no62 hp3 h
      omega
  · rw [sigma_eq (by norm_num)]; decide
  · rw [sigma_eq (by norm_num)]; decide
