import OMAStatements.S_mo_351003
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_351003.main := by
  intro C _ T
  exact ⟨⟨T.adj⟩, T.adj.rightAdjoint_preservesLimits⟩
