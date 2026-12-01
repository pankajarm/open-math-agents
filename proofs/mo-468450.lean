import OMAStatements.S_mo_468450
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_468450.main := by
  intro C _ X Y g hg
  refine ⟨g X (CategoryTheory.CategoryStruct.id X), fun Z h => ?_, fun f hf => ?_⟩
  · have := hg h (CategoryTheory.CategoryStruct.id X)
    simpa using this
  · have := hf X (CategoryTheory.CategoryStruct.id X)
    simpa using this.symm
