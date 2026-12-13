import OMAStatements.S_mo_107405
import Mathlib.Algebra.Homology.HomologicalComplexLimits

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_107405.main := by
  intro A ι _ _ c C D h
  exact ⟨fun _ i => inferInstance, fun hi => HomologicalComplex.epi_of_epi_f _ hi⟩
