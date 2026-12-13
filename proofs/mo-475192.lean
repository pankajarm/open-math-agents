import OMAStatements.S_mo_475192
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_475192.main := by
  intro k A _ _ _ _
  have hA : IsArtinianRing A := IsArtinianRing.of_finite k A
  refine ⟨hA, inferInstance, fun P hP => ?_⟩
  exact Ideal.IsPrime.isMaximal' hP
