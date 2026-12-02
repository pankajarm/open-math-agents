import OMAStatements.S_mo_194963
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_194963.main := by
  have h4 : OMA.S_mo_194963.cuts (ZMod 4) = OMA.S_mo_194963.cuts (Fin 4) := rfl
  have h2 : OMA.S_mo_194963.cuts (ZMod 2 × ZMod 2) = OMA.S_mo_194963.cuts (Fin 2 × Fin 2) := rfl
  have h5 : OMA.S_mo_194963.cuts (ZMod 5) = OMA.S_mo_194963.cuts (Fin 5) := rfl
  rw [h4, h2, h5]
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide
