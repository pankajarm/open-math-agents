import OMAStatements.S_mo_201487
import Mathlib

namespace OMA.W277e
open OMA.S_mo_201487 Matrix

lemma det_pivot (n : ℕ) : (pivot n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · apply Finset.prod_eq_one
    intro i _
    simp [pivot]
  · intro i j hij
    have h : i < j := hij
    have h' : i.val < j.val := h
    simp only [pivot]
    rw [if_neg]
    omega

lemma blocks (n a b : ℕ) :
    (bands n a b).submatrix (parityOrder n) (fun i => parityOrder n (Sum.swap i)) =
      fromBlocks (pivot n) (evenBands n a b) (evenBands n a b) (pivot n)ᵀ := by
  ext (i | i) (j | j) <;>
    simp only [submatrix_apply, Sum.swap_inl, Sum.swap_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply, bands, evenBands, pivot, parityOrder,
      Equiv.coe_fn_mk, atOffset] <;>
    (refine if_congr ?_ rfl rfl; constructor <;> intro h <;> omega)

lemma gen (n a b : ℕ) :
    let A := bands n a b
    let T := evenBands n a b
    let D := pivot n
    let S := Dᵀ - T * D⁻¹ * T
    let A' := A.submatrix (parityOrder n) (fun i => parityOrder n (Sum.swap i))
    D.det = 1 ∧ A'.det = S.det ∧
      A' = fromBlocks 1 0 (T * D⁻¹) 1 *
        fromBlocks D 0 0 S * fromBlocks 1 (D⁻¹ * T) 0 1 := by
  intro A T D S A'
  have hD : D.det = 1 := det_pivot n
  have hu : IsUnit D.det := by rw [hD]; exact isUnit_one
  have hfac : A' = fromBlocks 1 0 (T * D⁻¹) 1 *
        fromBlocks D 0 0 S * fromBlocks 1 (D⁻¹ * T) 0 1 := by
    have hA : A' = fromBlocks D T T Dᵀ := blocks n a b
    rw [hA, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
    congr 1
    simp only [S, Matrix.mul_assoc]
    abel
  refine ⟨hD, ?_, hfac⟩
  rw [hfac, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁,
    hD]
  simp

end OMA.W277e

theorem OMA.solution : type_of% @OMA.S_mo_201487.main :=
  OMA.W277e.gen 2621440 256 131072
