import OMAStatements.S_mo_432995
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_432995.main := by
  refine ⟨?_, by norm_num⟩
  intro x y hd hne
  obtain ⟨k, hk⟩ := hd
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
    rw [hx, hy] <;> omega
