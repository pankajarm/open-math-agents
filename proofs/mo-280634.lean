import OMAStatements.S_mo_280634
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_280634.main := by
  intro t
  simp only [OMA.S_mo_280634.f, pow_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp [derivative_mul]
  · simp [derivative_mul]; ring
  · simp [derivative_mul]; norm_num
