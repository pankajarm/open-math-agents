import OMAStatements.S_mo_239046
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_239046.main := by
  have hc : Tendsto (fun r : ℝ => Real.cosh (r / 2)) atTop atTop := by
    have h1 : Tendsto (fun r : ℝ => Real.exp (r / 2) / 2) atTop atTop := by
      have := Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
      exact this.atTop_div_const (by norm_num)
    refine tendsto_atTop_mono (fun r => ?_) h1
    rw [Real.cosh_eq]
    have := Real.exp_pos (-(r / 2))
    linarith
  have h2 : Tendsto (fun r : ℝ => ((Real.cosh (r / 2))⁻¹) ^ 4) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp hc).pow 4
    simpa using this
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hs : 0 < Real.sinh (r / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hc0 := Real.cosh_pos (r / 2)
  have : Real.sinh r = 2 * Real.sinh (r / 2) * Real.cosh (r / 2) := by
    rw [← Real.sinh_two_mul]; ring_nf
  rw [this]
  congr 1
  field_simp
