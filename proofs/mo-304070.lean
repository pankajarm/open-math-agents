import OMAStatements.S_mo_304070
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_304070.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    simp only [OMA.S_mo_304070.pairing]; ring
  · intro u v w
    simp [OMA.S_mo_304070.pairing, OMA.S_mo_304070.mul]; ring
  · intro u h
    have h0 := h ![0, 0, 0, 1]
    have h1 := h ![0, 0, 1, 0]
    have h2 := h ![0, 1, 0, 0]
    have h3 := h ![1, 0, 0, 0]
    simp [OMA.S_mo_304070.pairing] at h0 h1 h2 h3
    funext i
    fin_cases i <;> simp [h0, h1, h2, h3]
