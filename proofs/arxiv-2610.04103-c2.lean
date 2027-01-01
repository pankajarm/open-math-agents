import OMAStatements.S_arxiv_2610_04103_c2
import Mathlib

namespace Ke0Fig8

open OMA.S_arxiv_2610_04103_c2

/-- The integer inverse of `C`. -/
def Ci : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, -1, -1; 0, 1, -1, 0; 1, 0, 0, -1; 0, 1, -1, -1]

lemma C_mul_Ci : C * Ci = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [C, Ci, Matrix.mul_apply, Fin.sum_univ_four]

lemma Ci_mul_C : Ci * C = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [C, Ci, Matrix.mul_apply, Fin.sum_univ_four]

lemma C_det : C.det = -1 := by
  simp [C, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  decide

lemma B_det : B.det = -2 := by
  simp [B, Matrix.det_fin_two]

lemma toQ_mul {m n p : Type} [Fintype n] (M : Matrix m n ℤ) (N : Matrix n p ℤ) :
    toQ (M * N) = toQ M * toQ N := by
  unfold toQ
  exact (Matrix.map_mul (f := Int.castRingHom ℚ))

lemma toQ_one : toQ (1 : Matrix (Fin 4) (Fin 4) ℤ) = 1 := by
  unfold toQ; simp

lemma Cq_inv : (toQ C)⁻¹ = toQ Ci := by
  apply Matrix.inv_eq_right_inv
  rw [← toQ_mul, C_mul_Ci, toQ_one]

/-- The inverse of `B` over `ℚ`. -/
def Bqi : Matrix (Fin 2) (Fin 2) ℚ := !![-1, -1/2; 0, 1/2]

lemma Bq_inv : (toQ B)⁻¹ = Bqi := by
  apply Matrix.inv_eq_right_inv
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [toQ, B, Bqi, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma famed :
    (toQ B)⁻¹ * toQ A =
      toQ R * (toQ C)⁻¹ * toQ D + (toQ R * (toQ C)⁻¹ * toQ D).transpose + Delta := by
  rw [Bq_inv, Cq_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [toQ, A, R, Ci, D, Bqi, Delta, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_four] <;> norm_num

lemma gluing (t s : Fin 2 → ℚ) :
    Matrix.mulVec (toQ A) t = Matrix.mulVec (toQ B) s ↔ s 0 = -t 0 ∧ s 1 = 2 * t 1 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [toQ, A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    ext i; fin_cases i <;>
      simp [toQ, A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1] <;> ring

lemma image_B (v : Fin 2 → ℤ) : (∃ w : Fin 2 → ℤ, Matrix.mulVec B w = v) ↔ 2 ∣ v 1 := by
  constructor
  · rintro ⟨w, hw⟩
    have h1 := congrFun hw 1
    simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    exact ⟨w 1, by omega⟩
  · rintro ⟨k, hk⟩
    refine ⟨![-v 0 - k, k], ?_⟩
    ext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hk] <;> ring

end Ke0Fig8

open OMA.S_arxiv_2610_04103_c2 Ke0Fig8 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04103_c2.main := by
  refine ⟨C_det, ⟨Ci, C_mul_Ci, Ci_mul_C⟩, B_det, ?_, ?_, famed, gluing, image_B, ?_⟩
  · rw [C_det, B_det]; norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Bmu, Matrix.det_fin_two]
