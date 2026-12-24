import OMAStatements.S_mo_216025
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_216025.main := by
  intro T h
  classical
  rw [ComputablePred.computable_iff_re_compl_re']
  exact ⟨fun a => a.1, fun a => ⟨a, h⟩⟩
