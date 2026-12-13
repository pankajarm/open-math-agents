import OMAStatements.S_mo_495057
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_495057.main := by
  intro M mem j hext hj x y hxy
  apply hext
  intro z
  rw [hj z x, hj z y, hxy]
