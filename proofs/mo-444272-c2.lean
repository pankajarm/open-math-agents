import OMAStatements.S_mo_444272_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

open OMA.S_mo_444272_c2

theorem OMA.solution : type_of% @OMA.S_mo_444272_c2.main := by
  intro n X dim test basis V P sizes kronecker span mem nonzero vanish
  have formula (v : X → ℝ) (inV : v ∈ V) (simple : verySimple n dim v) (x : X) :
      v x = v (test 0) * basis 0 x := by
    obtain ⟨c, expr⟩ := span v inV
    have coordinate (i : Index n) : c i = v (test i) := by
      rw [expr]
      simp [kronecker]
    rw [expr, Finset.sum_eq_single (0 : Index n)]
    · rw [coordinate]
    · intro i _ hi
      have less : dim (test i) < n := by
        rw [sizes]
        have h : i.val < n/2+1 := i.isLt
        have h0 : i.val ≠ 0 := fun e => hi (Fin.ext e)
        omega
      rw [coordinate, simple _ less, zero_mul]
    · simp
  have nz : P (test 0) ≠ 0 := by
    intro eq
    apply nonzero
    funext x
    rw [formula P mem vanish x, eq, zero_mul]
    rfl
  intro v hv
  constructor
  · intro h
    refine ⟨v (test 0) / P (test 0), ?_, ?_⟩
    · intro x
      rw [formula v hv h x, formula P mem vanish x, ← mul_assoc, div_mul_cancel₀ _ nz]
    · intro a eq
      exact (eq_div_iff nz).2 (eq (test 0)).symm
  · rintro ⟨a, h, _⟩ x hx
    rw [h, vanish x hx, mul_zero]
