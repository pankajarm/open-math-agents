import OMAStatements.S_mo_270683
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_270683.main := by
  intro a ha
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    simp only
    nlinarith
  · intro x hx
    refine ⟨by nlinarith, by linarith, by linarith [Real.sqrt_nonneg x]⟩
  · have h1 : Filter.Tendsto (fun x : ℝ => a - x⁻¹) Filter.atTop (nhds (a - 0)) :=
      tendsto_const_nhds.sub tendsto_inv_atTop_zero
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    field_simp
