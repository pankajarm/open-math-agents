import OMAStatements.S_mo_269498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_269498.main := by
  refine ⟨Matrix.det_one, ?_, fun n => orderOf_one⟩
  simp [Matrix.trace_one]
