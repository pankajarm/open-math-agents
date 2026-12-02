import OMAStatements.S_mo_334438
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_334438.main := by
  refine ⟨{ toCategoryStruct := OMA.S_mo_334438.additiveCategoryStruct
            id_comp := ?_, comp_id := ?_, assoc := ?_ }, rfl⟩
  · intro X Y F
    rfl
  · intro X Y F
    rfl
  · intro W X Y Z F G H
    rfl
