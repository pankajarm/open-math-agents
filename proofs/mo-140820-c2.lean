import OMAStatements.S_mo_140820_c2
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_140820_c2.main := by
  intro n A u hA
  have hAi : A⁻¹.PosDef := hA.inv
  have hunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  set w := A⁻¹ *ᵥ u with hw
  have hnn : 0 ≤ u ⬝ᵥ w := by
    have := hAi.posSemidef.dotProduct_mulVec_nonneg u
    simpa using this
  have hs : (0 : ℝ) < 1 + u ⬝ᵥ w := by linarith
  have hsym : A⁻¹ᵀ = A⁻¹ := by
    have h := hAi.isHermitian
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hvm : u ᵥ* A⁻¹ = w := by
    rw [hw, ← vecMul_transpose, hsym]
  refine ⟨?_, by linarith, ?_⟩
  · apply hA.add_posSemidef
    simpa using posSemidef_vecMulVec_self_star u
  · apply Matrix.inv_eq_right_inv
    have h1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
    have h2 : A * vecMulVec w w = vecMulVec u w := by
      rw [mul_vecMulVec, hw, mulVec_mulVec, h1, one_mulVec]
    have h3 : vecMulVec u u * A⁻¹ = vecMulVec u w := by
      rw [vecMulVec_mul, hvm]
    have h4 : vecMulVec u u * vecMulVec w w = (u ⬝ᵥ w) • vecMulVec u w := by
      rw [vecMulVec_mul, vecMul_vecMulVec]
      ext i j
      simp [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [add_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.mul_smul, h1, h2, h3, h4, smul_smul]
    have : (1 + u ⬝ᵥ w)⁻¹ • vecMulVec u w + ((1 + u ⬝ᵥ w)⁻¹ * (u ⬝ᵥ w)) • vecMulVec u w
        = vecMulVec u w := by
      rw [← add_smul]
      rw [show (1 + u ⬝ᵥ w)⁻¹ + (1 + u ⬝ᵥ w)⁻¹ * (u ⬝ᵥ w) = 1 by
        field_simp]
      rw [one_smul]
    calc _ = 1 + (vecMulVec u w - ((1 + u ⬝ᵥ w)⁻¹ • vecMulVec u w
          + ((1 + u ⬝ᵥ w)⁻¹ * (u ⬝ᵥ w)) • vecMulVec u w)) := by abel
      _ = 1 := by rw [this, sub_self, add_zero]
