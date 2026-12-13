import OMAStatements.S_mo_401697
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_401697.main := by
  have hP : PreservesLimits nerveFunctor.{0, 0} :=
    nerveAdjunction.rightAdjoint_preservesLimits
  refine ⟨hP, ?_⟩
  intro _
  have : PreservesFiniteProducts nerveFunctor.{0, 0} := inferInstance
  letI : BraidedCategory Cat.{0, 0} := .ofCartesianMonoidalCategory
  letI : BraidedCategory SSet.{0} := .ofCartesianMonoidalCategory
  exact ⟨Functor.Braided.ofChosenFiniteProducts _⟩
