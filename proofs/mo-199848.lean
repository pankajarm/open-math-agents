import OMAStatements.S_mo_199848
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199848.main := by
  intro p b s t x
  refine ⟨by simp [OMA.S_mo_199848.u], ?_, ?_⟩
  · unfold OMA.S_mo_199848.u
    have h := ((hasDerivAt_id t).const_mul (s * Real.sqrt (1 + p ^ 2))).const_add (p * x + b)
    simpa using h
  · unfold OMA.S_mo_199848.u
    have h := ((hasDerivAt_id x).const_mul p).add_const (b + s * Real.sqrt (1 + p ^ 2) * t)
    simpa [add_assoc] using h
