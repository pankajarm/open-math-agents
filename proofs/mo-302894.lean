import OMAStatements.S_mo_302894
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302894.main := by
  intro A B U V _ hVU P Q hQP
  have h : (U * B * Q) * (P * A * V) = U * (B * A * V) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul]
  rw [h, Matrix.trace_mul_comm, Matrix.mul_assoc, hVU, Matrix.mul_one]
