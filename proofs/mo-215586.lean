import OMAStatements.S_mo_215586
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215586.main := by
  intro n A B h
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, mul_comm (Ring.inverse _), mul_assoc,
    Ring.inverse_mul_cancel _ h, mul_one]
