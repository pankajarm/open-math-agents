import OMAStatements.S_mo_182256
import Mathlib

theorem OMA.S_mo_182256.rowSimplex_mul' {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    OMA.S_mo_182256.rowSimplex (M * N) = N.vecMulLinear '' OMA.S_mo_182256.rowSimplex M := by
  unfold OMA.S_mo_182256.rowSimplex
  rw [LinearMap.image_convexHull, Set.image_insert_eq, map_zero, ← Set.range_comp]
  congr 2

theorem OMA.solution : type_of% @OMA.S_mo_182256.main := by
  intro d M N
  refine ⟨OMA.S_mo_182256.rowSimplex_mul' M N, ?_, ?_⟩
  · intro u v
    simp only [Matrix.vecMulLinear_apply]
    rw [Matrix.vecMul_transpose, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
  · intro h
    have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr h
    refine ⟨?_, ?_⟩
    · rw [← OMA.S_mo_182256.rowSimplex_mul', Matrix.mul_nonsing_inv _ hu]
    · intro i
      simp only [Matrix.vecMulLinear_apply]
      have : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ hu
      rw [← this]
      ext j
      simp [Matrix.row, Matrix.mul_apply, Matrix.vecMul, dotProduct]
