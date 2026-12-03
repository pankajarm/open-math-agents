import OMAStatements.S_mo_230748
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_230748.main := by
  intro a b c d e f h
  have h00 := h 0 0
  have h10 := h 1 0
  have hm10 := h (-1) 0
  have h01 := h 0 1
  have h0m1 := h 0 (-1)
  have h11 := h 1 1
  have h20 := h 2 0
  have h02 := h 0 2
  simp at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
