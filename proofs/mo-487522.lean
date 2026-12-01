import OMAStatements.S_mo_487522
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487522.main := by
  have h : ((1728 : ℂ) - 1729)⁻¹ = algebraMap ℤ ℂ (-1) := by norm_num
  rw [h]
  exact isIntegral_algebraMap
