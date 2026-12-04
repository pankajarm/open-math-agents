import OMAStatements.S_arxiv_1902_01766
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_01766.main := by
  intro n k s A B Q U₁ U₂ W H hQ hW hnest hArnoldi hH i j hij
  set V := fromRows (Q * U₁) (Q * U₂) with hV
  have key : U₁ᴴ * Qᴴ * (A * (Q * U₁) + B * (Q * U₂)) + U₂ᴴ * U₁ =
      (Vᴴ : Matrix (Fin k) (Fin n ⊕ Fin n) ℂ) * (fromBlocks A B 1 0 * V : Matrix (Fin n ⊕ Fin n) (Fin k) ℂ) := by
    rw [hV, fromBlocks_mul_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, conjTranspose_mul,
      conjTranspose_mul, Matrix.mul_assoc U₂ᴴ Qᴴ (Q * U₁), ← Matrix.mul_assoc Qᴴ Q U₁, hQ,
      Matrix.one_mul]
  rw [key, hArnoldi, ← Matrix.mul_assoc]
  have hVW : ∀ a b, ((Vᴴ : Matrix (Fin k) (Fin n ⊕ Fin n) ℂ) * W : Matrix (Fin k) (Fin (k + 1)) ℂ) a b = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (Fin.castSucc a) b := by
    intro a b
    rw [← hW, hnest]
    simp [Matrix.mul_apply]
  rw [Matrix.mul_apply]
  simp_rw [hVW, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  apply hH
  simpa using hij

