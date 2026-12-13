import OMAStatements.S_mo_333398
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_333398.main :=
  CategoryTheory.nerveAdjunction.rightAdjoint_preservesLimits
