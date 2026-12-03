import OMAStatements.S_mo_371583
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_371583.main := by
  intro n A B C hA hB hBC hCB
  have hC : C.transpose = C := by
    have h1 : C.transpose * B = 1 := by
      rw [← Matrix.transpose_one, ← hBC, Matrix.transpose_mul, hB]
    calc C.transpose = C.transpose * (B * C) := by rw [hBC, Matrix.mul_one]
      _ = C := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [Matrix.transpose_mul, hA, hC, Matrix.mul_assoc, hCB, Matrix.mul_one,
    ← Matrix.mul_assoc, hBC, Matrix.one_mul]

