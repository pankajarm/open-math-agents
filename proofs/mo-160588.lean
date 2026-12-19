import OMAStatements.S_mo_160588
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_160588.main :=
  fun _ _ _ _ _ _ _ _ _ B x y => B.le_opNorm₂ x y
