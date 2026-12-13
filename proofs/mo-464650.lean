import OMAStatements.S_mo_464650
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_464650.main := by
  intro A _ a
  rw [AddMonoidHom.mem_ker, funext_iff]
  refine forall_congr' fun n => ?_
  show (QuotientAddGroup.mk a : A ⧸ OMA.S_mo_464650.nMulSubgroup A n) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  rfl
