import OMAStatements.S_mo_396068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_396068.main := by
  intro a X C hX hs hC j
  have hs' : Summable fun i => a i j * X i := by
    refine Summable.of_norm_bounded (hs j) (fun i => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hX i)
  calc |∑' i, a i j * X i| = ‖∑' i, a i j * X i‖ := rfl
    _ ≤ ∑' i, ‖a i j * X i‖ := norm_tsum_le_tsum_norm hs'.norm
    _ ≤ ∑' i, |a i j| := by
      refine Summable.tsum_le_tsum (fun i => ?_) hs'.norm (hs j)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hX i)
    _ ≤ C := hC j

