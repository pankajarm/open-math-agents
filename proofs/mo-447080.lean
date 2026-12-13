import OMAStatements.S_mo_447080
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_447080 in
theorem OMA.sol_aux_447080_mul (z₁ w₁ z₂ w₂ : ℂ) :
    sp1ToSU2 z₁ w₁ * sp1ToSU2 z₂ w₂ =
      sp1ToSU2 (z₁ * z₂ - starRingEnd ℂ w₁ * w₂) (w₁ * z₂ + starRingEnd ℂ z₁ * w₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sp1ToSU2, Matrix.mul_apply, Fin.sum_univ_two, map_sub, map_mul, map_add] <;> ring

open OMA.S_mo_447080 in
theorem OMA.sol_aux_447080_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (A.conjTranspose * A = 1 ∧ Matrix.det A = 1) ↔
      ∃ z w : ℂ, starRingEnd ℂ z * z + starRingEnd ℂ w * w = 1 ∧ A = sp1ToSU2 z w := by
  constructor
  · rintro ⟨h1, h2⟩
    have hinv : A⁻¹ = A.conjTranspose := Matrix.inv_eq_left_inv h1
    have hadj : A⁻¹ = A.adjugate := by
      rw [Matrix.inv_def, h2]; simp
    rw [Matrix.adjugate_fin_two] at hadj
    have e := hinv.symm.trans hadj
    have e00 := congrFun (congrFun e 0) 0
    have e01 := congrFun (congrFun e 0) 1
    have e10 := congrFun (congrFun e 1) 0
    have e11 := congrFun (congrFun e 1) 1
    simp [Matrix.conjTranspose_apply] at e00 e01 e10 e11
    have h00 := congrFun (congrFun h1 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at h00
    refine ⟨A 0 0, A 1 0, ?_, ?_⟩
    · simpa using h00
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [sp1ToSU2]
      · rw [e01]; simp
      · exact e00.symm
  · rintro ⟨z, w, hzw, rfl⟩
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sp1ToSU2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      · exact hzw
      · ring
      · ring
      · linear_combination hzw
    · simp [sp1ToSU2, Matrix.det_fin_two]
      linear_combination hzw

open OMA.S_mo_447080 in
theorem OMA.solution : type_of% @OMA.S_mo_447080.main := by
  refine ⟨OMA.sol_aux_447080_mul, OMA.sol_aux_447080_iff, ?_, ?_, ?_⟩
  · intro R _ x y t
    simp only
    ring
  · intro cp cm σ χ h1 h2
    constructor <;> linarith
  · intro cp cm h1 h2
    constructor <;> linarith
