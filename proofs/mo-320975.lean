import OMAStatements.S_mo_320975
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320975.main := by
  intro f c w R hf hw
  rw [hf.circleIntegral_sub_inv_smul hw]
