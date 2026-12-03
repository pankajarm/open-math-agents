import OMAStatements.S_mo_457497
import Mathlib

theorem OMA.W201.aux : ∀ s : Finset (Fin 2 → Bool), OMA.S_mo_457497.valid s → s.card ≤ 2 := by
  intro s hs
  unfold OMA.S_mo_457497.valid OMA.S_mo_457497.distance at hs
  revert hs
  revert s
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_457497.main := by
  refine ⟨OMA.W201.aux, ?_⟩
  refine ⟨{fun _ => false, fun i => decide (i = 0)}, ?_, by decide⟩
  unfold OMA.S_mo_457497.valid OMA.S_mo_457497.distance
  decide +kernel
