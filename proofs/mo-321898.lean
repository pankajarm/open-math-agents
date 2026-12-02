import OMAStatements.S_mo_321898
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321898.main := by
  intro X op opInv h1 h2
  funext ⟨a, b, c⟩
  simp only [OMA.S_mo_321898.oneT, OMA.S_mo_321898.T1, OMA.S_mo_321898.T, Function.comp]
  rw [h1]
