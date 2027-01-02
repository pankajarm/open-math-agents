import OMAStatements.S_mo_352139_c2
import Mathlib

open OMA.S_mo_352139_c2 MeasureTheory Set

namespace W352139

lemma norm_integrand (p : ℝ) (ψ : E3 → ℂ) (x y : E3) :
    ‖lsIntegrand p ψ x y‖ = ‖ψ y‖ / (‖x - y‖ * ‖y‖) := by
  unfold lsIntegrand
  rw [norm_mul, norm_mul, norm_div, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, norm_div, norm_one]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_norm]
  field_simp

/-- The radial lower bound: `c / (2 r²)` outside radius `M`, zero inside. -/
noncomputable def lower (M c : ℝ) (r : ℝ) : ℝ := Set.indicator (Ioi M) (fun r => c / (2 * r ^ 2)) r

lemma not_integrable_lower (M c : ℝ) (hM : 0 < M) (hc : 0 < c) :
    ¬ Integrable (fun y : E3 => lower M c ‖y‖) := by
  intro h
  rw [integrable_fun_norm_addHaar] at h
  have h2 : IntegrableOn (fun _ : ℝ => c / 2) (Ioi M) := by
    have hm := h.mono_set (Ioi_subset_Ioi hM.le)
    refine hm.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr0 : 0 < r := hM.trans hr
    simp only [finrank_euclideanSpace_fin, lower, indicator_of_mem hr, smul_eq_mul]
    field_simp
  rw [integrableOn_const_iff] at h2
  rcases h2 with h2 | h2
  · rw [enorm_eq_zero] at h2; linarith
  · simp at h2

end W352139

open W352139 in
theorem OMA.solution : type_of% @OMA.S_mo_352139_c2.main := by
  intro p ψ R c hc hψ x hint
  set M : ℝ := max (max R ‖x‖) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMR : R ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMx : ‖x‖ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  apply not_integrable_lower M c (by linarith) hc
  refine hint.norm.mono ?_ (Filter.Eventually.of_forall fun y => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    refine Measurable.comp ?_ measurable_norm
    exact (measurable_const.div (by fun_prop)).indicator measurableSet_Ioi
  · simp only [Real.norm_eq_abs]
    by_cases hy : M < ‖y‖
    · have hy0 : 0 < ‖y‖ := by linarith
      have hxy : ‖x - y‖ ≤ 2 * ‖y‖ := by
        have := norm_sub_le x y
        linarith
      have hxy0 : 0 < ‖x - y‖ := by
        have := norm_sub_norm_le y x
        rw [norm_sub_rev] at this
        linarith
      have hpsi : c ≤ ‖ψ y‖ := hψ y (by linarith)
      have hl : lower M c ‖y‖ = c / (2 * ‖y‖ ^ 2) := by
        simp only [lower, indicator_of_mem (show ‖y‖ ∈ Ioi M from hy)]
      rw [hl, norm_integrand,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ c / (2 * ‖y‖ ^ 2)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖ψ y‖ / (‖x - y‖ * ‖y‖)),
        div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖y‖ ^ 2)
          (by positivity : (0 : ℝ) < ‖x - y‖ * ‖y‖)]
      calc c * (‖x - y‖ * ‖y‖) ≤ ‖ψ y‖ * (2 * ‖y‖ * ‖y‖) := by
            apply mul_le_mul hpsi (mul_le_mul_of_nonneg_right hxy hy0.le) (by positivity)
              (by positivity)
        _ = ‖ψ y‖ * (2 * ‖y‖ ^ 2) := by ring
    · have hl : lower M c ‖y‖ = 0 := by
        simp only [lower, indicator_of_notMem (show ‖y‖ ∉ Ioi M from hy)]
      rw [hl, abs_zero]
      positivity
