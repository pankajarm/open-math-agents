import OMAStatements.S_mo_392481
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392481.main := by
  intro p hp hp2
  obtain ⟨k, hk⟩ := (hp.eq_two_or_odd'.resolve_left hp2)
  have hk1 : 1 ≤ k := by
    rcases Nat.lt_or_ge k 1 with h | h
    · have : k = 0 := by omega
      subst this; simp at hk; subst hk; exact absurd hp Nat.not_prime_one
    · exact h
  have hpk : (p : ℤ) = 2 * k + 1 := by rw [hk]; push_cast; ring
  have hval : ((p : ℤ) - 1) / 2 = k := by rw [hpk]; omega
  rw [hval]
  constructor
  · refine ⟨k, by omega, by rw [hpk], ?_⟩
    rw [abs_of_nonneg (by positivity)]
    exact (max_eq_right (by exact_mod_cast hk1)).symm
  · rintro m ⟨x, hx0, hdvd, rfl⟩
    obtain ⟨t, ht⟩ := hdvd
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht; exact hx0 ht
    have habs : (p : ℤ) ≤ |2 * x + 1| := by
      rw [ht, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ p)]
      have : 1 ≤ |t| := Int.one_le_abs ht0
      nlinarith
    have : (k : ℤ) ≤ |x| := by
      rcases abs_cases (2 * x + 1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases x with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega
    exact le_trans this (le_max_right _ _)
