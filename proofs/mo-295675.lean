import OMAStatements.S_mo_295675
import Mathlib
-- Credit: @pankajarm

open Matrix

theorem OMA.trace_ctm_295675 {p : Type} [Fintype p] (X : Matrix p p ℂ) :
    Matrix.trace (Xᴴ * X) = ((∑ i, ∑ j, Complex.normSq (X j i) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_295675.main := by
  intro m n _ _ _ _ A B X Y
  have hnn : 0 ≤ ∑ i, ∑ j, Complex.normSq (X j i) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  refine ⟨Matrix.trace_kronecker A B, Matrix.conjTranspose_kronecker A B,
    Matrix.trace_mul_comm X Y, ?_, ?_, ?_⟩
  · rw [OMA.trace_ctm_295675, Complex.ofReal_re]; exact hnn
  · rw [OMA.trace_ctm_295675, Complex.ofReal_im]
  · rw [OMA.trace_ctm_295675, Complex.ofReal_eq_zero]
    constructor
    · intro h
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _] at h
      ext j i
      have h2 := h i (Finset.mem_univ _)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _] at h2
      exact Complex.normSq_eq_zero.1 (h2 j (Finset.mem_univ _))
    · rintro rfl; simp
