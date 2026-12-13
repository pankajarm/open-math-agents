import OMAStatements.S_mo_391903
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_391903.main := by
  intro A _ x y
  refine ⟨fun z => ?_, fun u v => ?_⟩
  · simp only [OMA.S_mo_391903.commLeftJMul, OMA.S_mo_391903.leftJMul, OMA.S_mo_391903.jMul]
    noncomm_ring
  · simp only [OMA.S_mo_391903.commLeftJMul, OMA.S_mo_391903.leftJMul, OMA.S_mo_391903.jMul]
    noncomm_ring
