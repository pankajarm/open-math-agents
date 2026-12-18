import OMAStatements.S_mo_249885
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_249885.main := by
  refine ⟨fun α f hf => ⟨Ultrafilter.of f, Ultrafilter.of_le f⟩, fun α u s t => Ultrafilter.union_mem_iff⟩
