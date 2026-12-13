import OMAStatements.S_mo_251256
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_251256.main := by
  intro d c lam s hd hc hlam hs
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hσ : 0 < s.re := lt_trans (by positivity) hs
  have hbase : ∀ n : ℕ, 0 < c * ((n + 1 : ℝ) ^ ((2 : ℝ) / (d : ℝ))) := fun n => by positivity
  have hpos : ∀ n, 0 < lam n := fun n => (hbase n).trans_le (hlam n)
  have hp : 1 < 2 * s.re / d := by
    rw [lt_div_iff₀ hdpos]; linarith
  have hsum : Summable (fun n : ℕ => c ^ (-s.re) * ((n + 1 : ℝ) ^ (-(2 * s.re / d)))) := by
    apply Summable.mul_left
    have h := (summable_nat_add_iff 1).mpr
      ((Real.summable_nat_rpow (p := -(2 * s.re / d))).mpr (by linarith))
    simpa using h
  have hnorm : Summable (fun n : ℕ => ‖(lam n : ℂ) ^ (-s)‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hsum
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hpos n), Complex.neg_re]
    calc lam n ^ (-s.re) ≤ (c * ((n + 1 : ℝ) ^ ((2 : ℝ) / (d : ℝ)))) ^ (-s.re) :=
          Real.rpow_le_rpow_of_nonpos (hbase n) (hlam n) (by linarith)
      _ = c ^ (-s.re) * ((n + 1 : ℝ) ^ (-(2 * s.re / d))) := by
          rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul (by positivity)]
          congr 2; ring
  exact ⟨hnorm, hnorm.of_norm⟩
