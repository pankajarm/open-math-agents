import OMAStatements.S_mo_322175
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_322175.main := by
  intro G _ _ p _ P Q hQ hle
  have h1 : IsPGroup p (Q ⊔ P.toSubgroup : Subgroup G) :=
    IsPGroup.to_sup_of_normal_right' hQ P.isPGroup' hle
  have h2 := P.is_maximal' h1 le_sup_right
  rw [← h2]
  exact le_sup_left
