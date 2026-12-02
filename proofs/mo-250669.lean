import OMAStatements.S_mo_250669
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250669.main := by
  refine ⟨2, -1, 0, 0, 3, -2, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro h
    simp only [Prod.mk.injEq] at h
    norm_num at h
  · intro t; simp; ring
  · intro t; simp; ring
