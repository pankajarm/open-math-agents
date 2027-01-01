import OMAStatements.S_mo_365272_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_365272_c2

theorem OMA.solution : type_of% @OMA.S_mo_365272_c2.main := by
  intro V φ periodic
  constructor
  · intro x n
    rw [periodic, add_right_comm]
  · intro g h d e
    refine ⟨?_, ?_, ?_⟩
    · intro v w
      unfold hess
      ring
    · intro critical
      constructor
      · intro v
        simp [grad, critical v]
      · intro v ker w
        simp [hess, critical v, ker w]
    · intro nz
      constructor
      · constructor
        · intro perturbed v
          exact (mul_eq_zero.mp (perturbed v)).resolve_left nz
        · intro critical v
          simp [grad, critical v]
      · intro critical v
        constructor
        · intro ker w
          have z := ker w
          simp only [hess, critical v, mul_zero, zero_mul, add_zero] at z
          exact (mul_eq_zero.mp z).resolve_left nz
        · intro ker w
          simp [hess, critical v, ker w]
