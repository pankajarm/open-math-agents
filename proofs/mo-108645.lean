import OMAStatements.S_mo_108645
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_108645

theorem x214w8_l2 {n : ℕ} (v : Fin n → ℝ) :
    l2norm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ := by
  rw [EuclideanSpace.norm_eq]; simp [l2norm, Real.norm_eq_abs, sq_abs]

theorem x214w8_mv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    A.mulVec x = ∑ j, x j • (fun i => A i j) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_108645.main := by
  intro n _ A
  intro M
  have hM : ∀ j, colNorm A j ≤ M := fun j => Finset.le_sup' (colNorm A) (Finset.mem_univ j)
  have hM0 : 0 ≤ M := le_trans (Real.sqrt_nonneg _) (hM ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩)
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [x214w8_mv, x214w8_l2, WithLp.toLp_sum]
    calc ‖∑ j, WithLp.toLp 2 (x j • fun i => A i j)‖
        ≤ ∑ j, ‖WithLp.toLp 2 (x j • fun i => A i j)‖ := norm_sum_le _ _
      _ = ∑ j, |x j| * colNorm A j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, colNorm, x214w8_l2]
      _ ≤ ∑ j, |x j| * M := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hM j) (abs_nonneg _)
      _ = l1norm x * M := by rw [l1norm, Finset.sum_mul]
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right hx hM0
      _ = M := one_mul M
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (colNorm A)
    refine ⟨Pi.single j 1, ?_, ?_⟩
    · simp [l1norm, Pi.single_apply, apply_ite]
    · have : A.mulVec (Pi.single j 1) = fun i => A i j := by
        ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [this]; exact hj.symm
