import OMAStatements.S_mo_495879
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_495879.main := by
  intro p G X _ _ _ hp hG
  have : Fact p.Prime := ⟨hp⟩
  exact hG.card_modEq_card_fixedPoints X
