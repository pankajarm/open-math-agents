import OMAStatements.S_mo_350227
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_350227.main := by
  intro E _ _ _ M m _ _ _
  exact ⟨0, le_rfl, fun x _ y _ nx ny _ _ => by simp⟩
