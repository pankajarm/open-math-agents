import OMAStatements.S_mo_4721
import Mathlib

open Matrix in
open scoped ComplexOrder MatrixOrder in
theorem OMA.solution : type_of% @OMA.S_mo_4721.main := by
  intro n H _
  have key : ∀ (A S : Matrix (Fin n) (Fin n) ℂ), (Sᴴ * A * S).trace = (A * (S * Sᴴ)).trace := by
    intro A S
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  constructor
  · rintro ⟨B, hB, hA⟩
    obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.posSemidef.nonneg
    have hBu : IsUnit B := hB.isUnit
    have hdet : B.det ≠ 0 := by
      rw [Matrix.isUnit_iff_isUnit_det] at hBu
      exact hBu.ne_zero
    have hyd : y.det ≠ 0 := by
      intro h0
      apply hdet
      rw [hy, Matrix.star_eq_conjTranspose, Matrix.det_mul, h0, mul_zero]
    have hyu : IsUnit y := (Matrix.isUnit_iff_isUnit_det y).2 (isUnit_iff_ne_zero.2 hyd)
    refine ⟨yᴴ, ?_, ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
      exact (isUnit_iff_ne_zero.2 hyd).star
    · intro A hAH
      rw [key, Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose, ← hy]
      exact hA A hAH
  · rintro ⟨S, hS, hA⟩
    refine ⟨S * Sᴴ, Matrix.PosDef.mul_conjTranspose_self S
      (Matrix.vecMul_injective_iff_isUnit.2 hS), ?_⟩
    intro A hAH
    rw [← key]
    exact hA A hAH
