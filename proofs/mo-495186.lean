import OMAStatements.S_mo_495186
import Mathlib

theorem OMA.S_mo_495186.key_aux (a b t : ℕ) (ha : a ≤ 6) (ht : t < a) (ht0 : 0 < t)
    (h : 9 * (4 * (a : ℤ) ^ 2 * b ^ 2 - (((b + t : ℕ) : ℤ) ^ 2 - a ^ 2 - b ^ 2) ^ 2)
      = 400 * (a : ℤ) ^ 4) : a = 6 ∧ b = 25 ∧ t = 4 := by
  push_cast at h
  interval_cases a <;> interval_cases t <;>
  · norm_num at h
    have hb : b ≤ 40 := by
      by_contra hc
      have : (41 : ℤ) ≤ b := by exact_mod_cast (not_le.mp hc)
      nlinarith
    interval_cases b <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_495186.main := by
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_495186.Good
    norm_num
  · intro a b c h
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨ha, hb, hc, h1, h2, h3⟩ := h
    have hbc : b < c := by nlinarith
    obtain ⟨t, rfl⟩ : ∃ t, c = b + t := ⟨c - b, by omega⟩
    have := OMA.S_mo_495186.key_aux a b t (by omega) (by omega) (by omega) h3
    omega
  · intro b c h
    obtain ⟨ha, hb, hc, h1, h2, h3⟩ := h
    have hbc : b < c := by nlinarith
    obtain ⟨t, rfl⟩ : ∃ t, c = b + t := ⟨c - b, by omega⟩
    have := OMA.S_mo_495186.key_aux 6 b t (by omega) (by omega) (by omega) h3
    omega
