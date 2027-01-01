import OMAStatements.S_mo_394635_c2
import Mathlib

open Matrix OMA.S_mo_394635_c2
open scoped Kronecker ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_394635_c2.main := by
  intro A B C _ _ _
  refine ⟨?_, ?_⟩
  · intro ρ
    ext b b'
    simp only [ptrL, ptrR, margAB]
    exact Finset.sum_comm
  · intro α τ hα hτ
    refine ⟨⟨hα.1.kronecker hτ.1, ?_⟩, ?_, ?_⟩
    · rw [trace_kronecker, hα.2, hτ.2, one_mul]
    · ext p q
      simp only [ptrL, kronecker_apply]
      rw [← Finset.sum_mul]
      have : ∑ a, α a a = 1 := hα.2
      rw [this, one_mul]
    · ext ⟨a, b⟩ ⟨a', b'⟩
      rw [kronecker_apply]
      simp only [margAB, ptrR, kronecker_apply]
      rw [Finset.mul_sum]
