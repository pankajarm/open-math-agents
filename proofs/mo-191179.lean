import OMAStatements.S_mo_191179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_191179.main := by
  intro A B C hA
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_191179.u; fun_prop
  · intro x y
    constructor
    · unfold OMA.S_mo_191179.u
      have h := ((hasDerivAt_pow 2 x).const_mul C).sub_const (A * y ^ 2)
      exact h.congr_deriv (by norm_num; ring)
    · unfold OMA.S_mo_191179.u
      have h := ((hasDerivAt_pow 2 y).const_mul A).const_sub (C * x ^ 2)
      exact h.congr_deriv (by norm_num; ring)
  · intro x y
    refine ⟨?_, hasDerivAt_const _ _, ?_⟩
    · simpa using (hasDerivAt_id x).const_mul (2 * C)
    · simpa using (hasDerivAt_id y).const_mul (-2 * A)
  · ring
  · unfold OMA.S_mo_191179.u
    intro h
    apply hA
    linarith

