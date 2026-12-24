import OMAStatements.S_mo_248759
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_248759.main := by
  intro w hw
  have h : ∀ i, (w i)^2 % 8 = 1 := by
    intro i
    obtain ⟨k, hk⟩ : ∃ k, w i = 2 * k + 1 := ⟨w i / 2, by have := hw i; omega⟩
    obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
    have : (w i)^2 = 8 * m + 1 := by
      rw [hk]; linear_combination 4 * hm
    omega
  have hs : (∑ i, (w i)^2) % 8 = 4 := by
    rw [Finset.sum_int_mod]
    simp [h]
  omega
