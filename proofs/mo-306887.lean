import OMAStatements.S_mo_306887
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_306887.main := by
  intro m a l g hl hg R
  have h0 : 0 ≤ ∑ i, a i ^ 2 / l i := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hl i).le
  have hg' : 0 < 1 / g := by positivity
  have hR : 0 < R := by simp only [R]; linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hR]
  have : 1 / g ≤ R := by simp only [R]; linarith
  have := mul_le_mul_of_nonneg_left this hg.le
  rw [mul_one_div_cancel hg.ne'] at this
  linarith
