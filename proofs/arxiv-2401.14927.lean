import OMAStatements.S_arxiv_2401_14927
import Mathlib

namespace OMA.W204_2401

open Polynomial OMA.S_arxiv_2401_14927

theorem lap_transpose {n : ℕ} (a : VertexPair n → ℕ) :
    (reducedLaplacian a).transpose = reducedLaplacian a := by
  unfold reducedLaplacian
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.transpose_transpose, Matrix.mul_assoc]

theorem lap_det_nonneg {n : ℕ} (a : VertexPair n → ℕ) :
    0 ≤ (reducedLaplacian a).det := by
  have hD : (Matrix.diagonal (fun e : VertexPair n => (a e : ℝ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun e => by simp)
  have h := hD.mul_mul_conjTranspose_same (incidence n)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h.det_nonneg

theorem poly_eq {n : ℕ} (a : VertexPair n → ℕ) :
    graphPolynomial a = (X + 1) ^ n * C (reducedLaplacian a).det := by
  unfold graphPolynomial
  dsimp only
  have ht : ((reducedLaplacian a).map (C : ℝ →+* ℝ[X])).transpose =
      (reducedLaplacian a).map (C : ℝ →+* ℝ[X]) := by
    rw [← Matrix.transpose_map, lap_transpose]
  rw [ht]
  have : (reducedLaplacian a).map (C : ℝ →+* ℝ[X]) + (X : ℝ[X]) •
      (reducedLaplacian a).map (C : ℝ →+* ℝ[X]) =
      (X + 1 : ℝ[X]) • (reducedLaplacian a).map (C : ℝ →+* ℝ[X]) := by
    rw [add_smul, one_smul, add_comm]
  rw [this, Matrix.det_smul, Fintype.card_fin]
  congr 1
  rw [RingHom.map_det]
  rfl

theorem coeff_eq {n : ℕ} (a : VertexPair n → ℕ) (k : ℕ) :
    (graphPolynomial a).coeff k = (n.choose k : ℝ) * (reducedLaplacian a).det := by
  rw [poly_eq, coeff_mul_C, coeff_X_add_one_pow]

theorem norm_eq {n : ℕ} (a : VertexPair n → ℕ) (k : ℕ) (hk : k ≤ n) :
    normalizedCoeff (graphPolynomial a) n k = (reducedLaplacian a).det := by
  unfold normalizedCoeff
  rw [coeff_eq]
  have : (n.choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk).ne'
  field_simp

end OMA.W204_2401

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_14927.main := by
  intro n a _
  refine ⟨fun k _ => ?_, fun k hk0 hkn => ?_⟩
  · rw [OMA.W204_2401.coeff_eq]
    exact mul_nonneg (Nat.cast_nonneg _) (OMA.W204_2401.lap_det_nonneg a)
  · rw [OMA.W204_2401.norm_eq a (k + 1) (by omega), OMA.W204_2401.norm_eq a (k - 1) (by omega),
      OMA.W204_2401.norm_eq a k (by omega), sq]
