import OMAStatements.S_mo_498332
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_498332.main := by
  intro C D _ _ _ hD L
  refine ⟨CategoryTheory.isLeftAdjoint_iff_hasTerminal_costructuredArrow, ?_⟩
  intro R S h1 h2 Y
  exact ‹Skeletal C› ⟨(h1.rightAdjointUniq h2).app Y⟩

