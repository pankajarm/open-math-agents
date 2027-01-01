import OMAStatements.S_mo_419300_c2
import Mathlib

private noncomputable def U : ℝ → ℝ := fun r => Real.sqrt r - 1
private noncomputable def V : ℝ → ℝ := fun r => (2 * Real.sqrt r)⁻¹
private noncomputable def W : ℝ → ℝ := fun r => -(4 * Real.sqrt r * r)⁻¹

private theorem sqrt_pos' {r : ℝ} (hr : 0 < r) : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr

private theorem hasDerivAt_U {r : ℝ} (hr : 0 < r) : HasDerivAt U (V r) r := by
  have h := (Real.hasDerivAt_sqrt (ne_of_gt hr)).sub_const 1
  refine h.congr_deriv ?_
  rw [V]
  rw [one_div]

private theorem hasDerivAt_V {r : ℝ} (hr : 0 < r) : HasDerivAt V (W r) r := by
  have hs : (0:ℝ) < Real.sqrt r := sqrt_pos' hr
  have h1 : HasDerivAt (fun x => 2 * Real.sqrt x) (2 * (1 / (2 * Real.sqrt r))) r :=
    (Real.hasDerivAt_sqrt (ne_of_gt hr)).const_mul 2
  have h2 := h1.inv (by positivity)
  refine h2.congr_deriv ?_
  have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  rw [W]
  field_simp
  nlinarith [hsq, hs, hr]

private theorem pde {r : ℝ} (hr : 0 < r) :
    (1 + (1:ℝ)) * W r + ((2:ℝ) - 1) * V r / r = 0 := by
  have hs : (0:ℝ) < Real.sqrt r := sqrt_pos' hr
  rw [W, V]
  field_simp
  ring

private theorem unbounded (K : ℝ) : ∃ r ∈ Set.Ioo (0:ℝ) 1, K < |V r| := by
  set t : ℝ := (2 * (|K| + 1))⁻¹ with ht
  have hK : (0:ℝ) < |K| + 1 := by positivity
  have htpos : 0 < t := by rw [ht]; positivity
  have htle : t ≤ 1 / 2 := by
    rw [ht, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith [abs_nonneg K])
  refine ⟨t ^ 2, ⟨by positivity, by nlinarith [htpos, htle]⟩, ?_⟩
  have hsq : Real.sqrt (t ^ 2) = t := by
    rw [Real.sqrt_sq htpos.le]
  have hv : V (t ^ 2) = |K| + 1 := by
    rw [V, hsq, ht]
    field_simp
  rw [hv, abs_of_pos hK]
  linarith [le_abs_self K]

theorem OMA.solution : type_of% @OMA.S_mo_419300_c2.main := by
  refine ⟨U, V, W, fun _ => 0, ?_, ?_, ?_, ?_, ?_, fun _ => rfl, unbounded⟩
  · exact (Real.continuous_sqrt.sub continuous_const).continuousOn
  · simp [U]
  · apply ContinuousOn.inv₀
    · exact (continuous_const.mul Real.continuous_sqrt).continuousOn
    · intro r hr
      have := sqrt_pos' hr.1
      positivity
  · apply ContinuousOn.neg
    apply ContinuousOn.inv₀
    · exact ((continuous_const.mul Real.continuous_sqrt).mul continuous_id).continuousOn
    · intro r hr
      have := sqrt_pos' hr.1
      have := hr.1
      positivity
  · intro r hr
    exact ⟨hasDerivAt_U hr.1, hasDerivAt_V hr.1, pde hr.1⟩
