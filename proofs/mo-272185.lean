import OMAStatements.S_mo_272185
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_272185.main := by
  intro n U Y hU
  have : (Uᴴ * Y * U)ᴴ * (Uᴴ * Y * U) = Uᴴ * (Yᴴ * Y) * U := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Uᴴ * (Yᴴ * U) * (Uᴴ * Y * U) = Uᴴ * Yᴴ * (U * Uᴴ) * Y * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (Yᴴ * Y) * U := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [this, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
