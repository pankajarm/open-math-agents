import OMAStatements.S_mo_194634
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_194634.main := by
  intro φ d c x h
  refine ⟨?_, by ring⟩
  have := ((h.neg).exp).const_mul c
  simp only [Pi.neg_apply] at this
  exact this.congr_deriv (by ring)

