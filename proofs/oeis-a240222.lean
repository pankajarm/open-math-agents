import OMAStatements.S_oeis_a240222
import Mathlib

namespace OMA.W234

open OMA.S_oeis_a240222

theorem word_succ (n : ℕ) : word (n+2) = Step.u :: Step.d :: Step.d :: word (n+1) := by
  simp [word, List.replicate_succ]

theorem follows_one (m : ℕ) : Follows 1 m ↔ m % 2 = 1 := by
  unfold Follows
  simp only [word, Nat.sub_self, List.replicate_zero, List.flatten_nil, List.nil_append, run, step]
  by_cases h : m % 2 = 1
  · have h2 : (3 * m + 1) % 2 = 0 := by omega
    simp [h, h2]
  · simp [h]

theorem follows_succ (n m : ℕ) : Follows (n+2) m ↔
    m % 2 = 1 ∧ (3*m+1)/2 % 2 = 0 ∧ Follows (n+1) ((3*m+1)/2/2) := by
  unfold Follows
  rw [word_succ]
  simp only [run, step]
  by_cases h : m % 2 = 1
  · have h2 : (3 * m + 1) % 2 = 0 := by omega
    by_cases h3 : (3*m+1)/2 % 2 = 0
    · simp [h, h2, h3]
    · simp [h, h2, h3]
  · simp [h]

theorem key (n : ℕ) : ∀ m : ℕ, Follows (n+1) m ↔ ∃ k : ℕ, m = 1 + 2 ^ (2*n+1) * k := by
  induction n with
  | zero =>
    intro m
    rw [follows_one]
    constructor
    · intro h; exact ⟨m / 2, by simp; omega⟩
    · rintro ⟨k, rfl⟩; simp
  | succ n ih =>
    intro m
    rw [follows_succ, ih]
    have hp : 2 ^ (2 * (n+1) + 1) = 4 * 2 ^ (2*n+1) := by
      rw [show 2 * (n+1) + 1 = (2*n+1) + 2 by ring, pow_add]; ring
    rw [hp]
    constructor
    · rintro ⟨h1, h2, k, hk⟩
      obtain ⟨b, rfl⟩ : ∃ b, m = 4 * b + 1 := ⟨m / 4, by omega⟩
      have hb : (3 * (4 * b + 1) + 1) / 2 / 2 = 3 * b + 1 := by omega
      rw [hb] at hk
      have h3 : 3 * b = 2 ^ (2*n+1) * k := by omega
      have h4 : (3 : ℕ) ∣ 2 ^ (2*n+1) * k := ⟨b, h3.symm⟩
      have hc : Nat.Coprime 3 (2 ^ (2*n+1)) := by
        apply Nat.Coprime.pow_right; norm_num
      obtain ⟨c, rfl⟩ := hc.dvd_of_dvd_mul_left h4
      refine ⟨c, ?_⟩
      have : b = 2 ^ (2*n+1) * c := by
        have : 3 * b = 3 * (2 ^ (2*n+1) * c) := by rw [h3]; ring
        omega
      subst this; ring
    · rintro ⟨c, rfl⟩
      set P := 2 ^ (2*n+1)
      have e : 4 * P * c = 4 * (P * c) := by ring
      rw [e]
      generalize hq : P * c = q
      refine ⟨by omega, by omega, 3 * c, ?_⟩
      have : P * (3 * c) = 3 * q := by rw [← hq]; ring
      rw [this]
      omega

end OMA.W234

theorem OMA.solution : type_of% @OMA.S_oeis_a240222.main := by
  intro n hn m
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [OMA.W234.key j]
  simp only [OMA.S_oeis_a240222.M]
  rw [show 2 * (j+1) - 1 = 2*j+1 by omega]
