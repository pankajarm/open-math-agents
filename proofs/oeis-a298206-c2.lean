import OMAStatements.S_oeis_a298206_c2
import Mathlib

namespace OMA.P298206c2

open OMA.S_oeis_a298206_c2

private lemma pow_le_pow_six (x : ℕ) : x ^ 3 ≤ x ^ 6 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · exact Nat.pow_le_pow_right hx (by norm_num)

private lemma value_reduce (n b : ℕ) : value n b = value 0 (b ^ 2 ^ n) := by
  unfold value
  simp only [pow_zero, mul_one, ← pow_mul]
  rw [Nat.mul_comm (2 ^ n) 6, Nat.mul_comm (2 ^ n) 3]

private lemma three_dvd_iff (x : ℕ) : 3 ∣ value 0 x ↔ x % 3 = 2 := by
  have hA : x ^ 6 % 3 = (x % 3) ^ 6 % 3 := Nat.pow_mod x 6 3
  have hB : x ^ 3 % 3 = (x % 3) ^ 3 % 3 := Nat.pow_mod x 3 3
  have hle : x ^ 3 ≤ x ^ 6 := pow_le_pow_six x
  have hr : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  unfold value
  simp only [pow_zero, mul_one]
  rcases hr with hr | hr | hr <;> rw [hr] at hA hB <;> norm_num at hA hB <;> omega

private lemma square_not_two_mod_three (y : ℕ) : y ^ 2 % 3 ≠ 2 := by
  have h : y ^ 2 % 3 = (y % 3) ^ 2 % 3 := Nat.pow_mod y 2 3
  have hr : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hr with hr | hr | hr <;> rw [hr] at h <;> norm_num at h <;> omega

private lemma not_three_dvd (n b : ℕ) (hn : 1 ≤ n) : ¬ (3 ∣ value n b) := by
  rw [value_reduce n b, three_dvd_iff]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have he : b ^ 2 ^ (m + 1) = (b ^ 2 ^ m) ^ 2 := by
    rw [← pow_mul]
    ring_nf
  rw [he]
  exact square_not_two_mod_three _

private lemma least_zero : IsLeast {b : ℕ | 2 ≤ b ∧ (value 0 b).Prime} 6 := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    show (value 0 6).Prime
    norm_num [value]
  · rintro b ⟨hb, hp⟩
    by_contra hcon
    interval_cases b <;> norm_num [value] at hp

end OMA.P298206c2

theorem OMA.solution : type_of% @OMA.S_oeis_a298206_c2.main :=
  ⟨OMA.P298206c2.value_reduce, OMA.P298206c2.three_dvd_iff, OMA.P298206c2.not_three_dvd,
    OMA.P298206c2.least_zero⟩
