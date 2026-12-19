import OMAStatements.S_mo_313026
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_313026.main := by
  intro Ω V G B T _ μ _ _ _ _ _ _ _ _ val grad D N S _ g gh f h u uh hu huh hDuh hweak hgal
    mesh C K hmesh hC hK hdual w hw hDw lift hlift
  have orth : ∀ v ∈ S, D v = 0 → inner ℝ (grad (u - uh)) (grad v) = 0 := by
    intro v hv hDv
    rw [map_sub, inner_sub_left, hweak v hDv, hgal v hv hDv, sub_self]
  have part1 : ‖grad (u - uh)‖ ≤ ‖grad (u - w)‖ := by
    have ht : w - uh ∈ S := S.sub_mem hw huh
    have hDt : D (w - uh) = 0 := by rw [map_sub, hDw, hDuh, sub_self]
    have hdec : u - w = (u - uh) - (w - uh) := by abel
    have h2 := norm_sub_sq_real (grad (u - uh)) (grad (w - uh))
    rw [orth _ ht hDt, ← map_sub, ← hdec] at h2
    have h3 : ‖grad (u - uh)‖ ^ 2 ≤ ‖grad (u - w)‖ ^ 2 := by
      nlinarith [sq_nonneg ‖grad (w - uh)‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h3
  refine ⟨part1, ?_⟩
  set e := u - uh with he
  set q := val (e - lift) with hq
  have hDe0 : D (e - lift) = 0 := by rw [map_sub, he, map_sub, hu, hDuh, hlift, sub_self]
  obtain ⟨z, hz0, hz, hzK, zh, hzhS, hzh0, hzhC⟩ := hdual q
  have key := hz (e - lift) hDe0
  rw [← hq, real_inner_self_eq_norm_sq, map_sub, inner_sub_left] at key
  have hez : inner ℝ (grad e) (grad z) = inner ℝ (grad e) (grad (z - zh)) := by
    rw [map_sub (grad) z zh, inner_sub_right, orth zh hzhS hzh0, sub_zero]
  rw [hez] at key
  have b1 : inner ℝ (grad e) (grad (z - zh)) ≤ ‖grad e‖ * (C * mesh * ‖q‖) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hzhC (norm_nonneg _))
  have b2 : -(inner ℝ (grad lift) (grad z)) ≤ ‖grad lift‖ * (K * ‖q‖) := by
    have := abs_real_inner_le_norm (grad lift) (grad z)
    have := mul_le_mul_of_nonneg_left hzK (norm_nonneg (grad lift))
    linarith [neg_abs_le (inner ℝ (grad lift) (grad z))]
  have hqb : ‖q‖ ≤ C * mesh * ‖grad e‖ + K * ‖grad lift‖ := by
    rcases (norm_nonneg q).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have : ‖q‖ * ‖q‖ ≤ ‖q‖ * (C * mesh * ‖grad e‖ + K * ‖grad lift‖) := by nlinarith
      exact le_of_mul_le_mul_left this hpos
  have hve : val e = q + val lift := by rw [hq, ← map_add, sub_add_cancel]
  rw [hve]
  have hCm : 0 ≤ C * mesh := mul_nonneg hC hmesh.le
  calc ‖q + val lift‖ ≤ ‖q‖ + ‖val lift‖ := norm_add_le _ _
    _ ≤ C * mesh * ‖grad e‖ + K * ‖grad lift‖ + ‖val lift‖ := by linarith
    _ ≤ C * mesh * ‖grad (u - w)‖ + ‖val lift‖ + K * ‖grad lift‖ := by
      nlinarith [mul_le_mul_of_nonneg_left part1 hCm]
