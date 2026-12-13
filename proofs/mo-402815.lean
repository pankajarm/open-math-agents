import OMAStatements.S_mo_402815
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_402815.main := by
  refine ⟨⟨monTypeEquivalenceMon⟩, fun R _ => ⟨ModuleCat.monModuleEquivalenceAlgebra⟩⟩
