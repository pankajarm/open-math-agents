import OMAStatements.S_mo_438707
import Mathlib
-- Credit: @pankajarm

open scoped ComplexOrder Matrix

theorem OMA.solution : type_of% @OMA.S_mo_438707.main := by
  intro N A B C c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.trace_mul_comm]
  · rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  · rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  · intro hA
    have hAA : A * A = Aᴴ * A := by rw [hA.eq]
    have h0 : 0 ≤ (Aᴴ * A).trace := (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg
    rw [Complex.nonneg_iff] at h0
    rw [hAA]
    refine ⟨h0.1, ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
      exact Complex.ext h h0.2.symm
    · subst h; simp
  · intro hA hB; exact hA.add hB
  · intro hA hc
    exact hA.smul (a := (c : ℂ)) (by exact_mod_cast hc)
