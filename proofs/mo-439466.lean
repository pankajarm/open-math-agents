import OMAStatements.S_mo_439466
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439466.main := by
  intro F hF ε hε h
  obtain ⟨v, hv⟩ := hF (1, 0)
  have := h v
  rw [hv, mul_assoc] at this
  simp at this
  generalize v.1 * v.2 = t at this
  omega
