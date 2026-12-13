import OMAStatements.S_mo_312163
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_312163 in
lemma trace_self_x214 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (M * M.conjTranspose) =
      ((∑ i, ∑ j, Complex.normSq (M i j) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj]
  push_cast
  rfl

lemma trace_self_eq_zero_x214 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (M * M.conjTranspose) = 0 ↔ M = 0 := by
  rw [trace_self_x214, Complex.ofReal_eq_zero]
  constructor
  · intro h
    replace h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
      (fun j _ => Complex.normSq_nonneg (M i j)))).mp h
    ext i j
    have h2 := h i (Finset.mem_univ _)
    replace h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (M i j))).mp h2
    simpa using h2 j (Finset.mem_univ _)
  · rintro rfl
    simp

theorem OMA.solution : type_of% @OMA.S_mo_312163.main := by
  refine ⟨?_, fun n M => trace_self_eq_zero_x214 M⟩
  intro n A _ _ π
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f₁ f₁' f₂
    simp [OMA.S_mo_312163.tracePairing, add_mul, Matrix.trace_add]
  · intro c f₁ f₂
    simp [OMA.S_mo_312163.tracePairing, Matrix.trace_smul]
  · intro f₁ f₂ f₂'
    simp [OMA.S_mo_312163.tracePairing, mul_add, Matrix.trace_add, Matrix.conjTranspose_add]
  · intro c f₁ f₂
    simp [OMA.S_mo_312163.tracePairing, Matrix.trace_smul, Matrix.conjTranspose_smul]
  · intro f₁ f₂
    simp only [OMA.S_mo_312163.tracePairing]
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · intro f
    simp only [OMA.S_mo_312163.tracePairing]
    rw [trace_self_x214]
    simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _))
