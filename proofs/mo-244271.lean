import OMAStatements.S_mo_244271
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_244271.main := by
  intro B _ _ E hE
  have hint : interior (E : Set B) = ∅ := by
    by_contra h
    exact hE (Submodule.eq_top_of_nonempty_interior' E (Set.nonempty_iff_ne_empty.2 h))
  refine ⟨hint, fun hc => ?_⟩
  rw [IsNowhereDense, hc.closure_eq]
  exact hint
