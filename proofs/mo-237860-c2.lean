import OMAStatements.S_mo_237860_c2
import Mathlib

open Matrix

private theorem det_eq_zero_of_odd {n : ℕ} (hn : Odd n) (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : Aᵀ = -A) : A.det = 0 := by
  have h1 : A.det = (-1) ^ n * A.det := by
    conv_lhs => rw [← Matrix.det_transpose A, hA]
    simp [Matrix.det_neg]
  rw [hn.neg_one_pow] at h1
  linarith [h1]

private def Jm : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; -1, 0]

private theorem Jm_transpose : Jmᵀ = -Jm := by
  unfold Jm
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem Jm_sq : Jm * Jm = -1 := by
  unfold Jm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

private theorem bd_neg (m : ℕ) :
    (Matrix.blockDiagonal fun _ : Fin m => -Jm) =
      -Matrix.blockDiagonal (fun _ : Fin m => Jm) := by
  ext i j
  simp [Matrix.blockDiagonal_apply]
  split <;> simp

private theorem bd_one (m : ℕ) :
    (Matrix.blockDiagonal fun _ : Fin m => (-1 : Matrix (Fin 2) (Fin 2) ℚ)) =
      -(1 : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℚ) := by
  ext i j
  simp [Matrix.blockDiagonal_apply, Matrix.one_apply, Prod.ext_iff]
  split <;> simp_all

private theorem even_exists (m : ℕ) : ∃ A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℚ,
    Aᵀ = -A ∧ A * A = -1 ∧ IsUnit A.det := by
  set e : Fin 2 × Fin m ≃ Fin (2 * m) := finProdFinEquiv with he
  set B : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℚ :=
    Matrix.blockDiagonal (fun _ : Fin m => Jm) with hB
  have hBt : Bᵀ = -B := by
    rw [hB, Matrix.blockDiagonal_transpose]
    simp only [Jm_transpose]
    exact bd_neg m
  have hBsq : B * B = -1 := by
    rw [hB, ← Matrix.blockDiagonal_mul]
    simp only [Jm_sq]
    exact bd_one m
  have hsq : (B.submatrix e.symm e.symm) * (B.submatrix e.symm e.symm) = -1 := by
    rw [Matrix.submatrix_mul_equiv B B _ e.symm _, hBsq]
    ext i j
    simp [Matrix.submatrix_apply, Matrix.one_apply, Matrix.neg_apply]
  refine ⟨B.submatrix e.symm e.symm, ?_, hsq, ?_⟩
  · rw [Matrix.transpose_submatrix, hBt]
    rfl
  · have hd : (B.submatrix e.symm e.symm).det * (B.submatrix e.symm e.symm).det = 1 := by
      rw [← Matrix.det_mul, hsq, Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin,
        Even.neg_one_pow ⟨m, two_mul m⟩]
    exact isUnit_iff_exists_inv.mpr ⟨_, hd⟩

private theorem inv_involution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : Aᵀ = -A)
    (hu : IsUnit A.det) : (A⁻¹)ᵀ = -A⁻¹ ∧ IsUnit (A⁻¹).det ∧ A⁻¹⁻¹ = A := by
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hu
  have hinv : IsUnit (A⁻¹).det := by
    refine isUnit_iff_exists_inv.mpr ⟨A.det, ?_⟩
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul A hu, Matrix.det_one]
  refine ⟨?_, hinv, Matrix.nonsing_inv_nonsing_inv A hu⟩
  rw [Matrix.transpose_nonsing_inv, hA]
  refine Matrix.inv_eq_right_inv ?_
  rw [neg_mul_neg]
  exact hmul

theorem OMA.solution : type_of% @OMA.S_mo_237860_c2.main := by
  refine ⟨fun n hn A hA => det_eq_zero_of_odd hn A hA, even_exists, ?_⟩
  intro n A hA hu
  exact inv_involution A hA hu
