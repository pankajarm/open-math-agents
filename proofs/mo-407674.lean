import OMAStatements.S_mo_407674
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407674.main := by
  intro n Ω σ _ x hx
  have hmeas : MeasurableSet (frontier Ω) := isClosed_frontier.measurableSet
  calc (∫ z in frontier Ω, (1 : ℝ) / dist x z ^ (n - 1) ∂σ)
      ≤ ∫ z in frontier Ω, (1 : ℝ) / Metric.infDist x (frontier Ω) ^ (n - 1) ∂σ := by
        refine MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun z => by positivity)
          (MeasureTheory.integrable_const _) ?_
        refine (MeasureTheory.ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall fun z hz => ?_)
        have h1 : Metric.infDist x (frontier Ω) ≤ dist x z := Metric.infDist_le_dist_of_mem hz
        exact one_div_le_one_div_of_le (pow_pos hx _) (pow_le_pow_left₀ hx.le h1 _)
    _ = σ.real (frontier Ω) / Metric.infDist x (frontier Ω) ^ (n - 1) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul]
        ring

