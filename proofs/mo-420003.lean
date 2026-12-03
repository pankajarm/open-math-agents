import OMAStatements.S_mo_420003
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_420003.main := by
  intro F
  have hF : LinearMap.ker F ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF
  exact ⟨v, hne, hv⟩
