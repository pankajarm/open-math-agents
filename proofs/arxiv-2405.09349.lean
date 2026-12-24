import OMAStatements.S_arxiv_2405_09349
import Mathlib

open scoped Kronecker

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_09349.main := by
  intro m r a b hm hr e A
  have he : e ^ 2 = (r:ℂ)^2 + (m:ℂ)^2 := by
    show ((Real.sqrt (r ^ 2 + m ^ 2) : ℝ) : ℂ)^2 = _
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast; ring
  have he0 : e ≠ 0 := by
    show ((Real.sqrt (r ^ 2 + m ^ 2) : ℝ) : ℂ) ≠ 0
    rw [Ne, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  have h1 : ∀ W X : OMA.S_arxiv_2405_09349.Block, (1 / 2 : ℂ) • ((1 + X) * W * (1 + X)) +
      (1 / 2 : ℂ) • ((1 - X) * W * (1 - X)) = W + X * W * X := by
    intro W X
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one]
    module
  rw [h1]
  simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [OMA.S_arxiv_2405_09349.weights, OMA.S_arxiv_2405_09349.symbol,
      OMA.S_arxiv_2405_09349.sigma1, OMA.S_arxiv_2405_09349.sigma3,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
      Matrix.one_apply] <;>
    field_simp <;> (try rw [he]) <;> ring
