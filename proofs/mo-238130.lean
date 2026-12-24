import OMAStatements.S_mo_238130
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_238130.main := by
  rintro ⟨x, y, a, h, h1, h2⟩
  have hy : y * (1 + a^2) = 0 := by
    subst h2
    linear_combination -h1
  have hy0 : y = 0 := by
    rcases mul_eq_zero.mp hy with h3 | h3
    · exact h3
    · nlinarith [sq_nonneg a]
  subst hy0
  simp at h2
  subst h2
  simp at h
