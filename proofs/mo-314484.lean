import OMAStatements.S_mo_314484
import Mathlib
-- Credit: @pankajarm

open MeasureTheory


theorem OMA.solution : type_of% @OMA.S_mo_314484.main := by
  intro E _ μ n k ω ω' bound c x₀ s hs hmeas hint hmeas' hbound hbint hdiff
  refine ⟨?_, ?_⟩
  · intro v
    let L : ContinuousAlternatingMap ℝ (Fin n → ℝ) ℝ (Fin k) →L[ℝ] ℝ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Fin n → ℝ) ℝ v).comp
        (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ)
          (E := Fin n → ℝ) (F := ℝ) (ι := Fin k)).toContinuousLinearMap
    have hL : ∀ f, L f = f v := fun f => rfl
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← hL, ← L.integral_comp_comm hint]
    rfl
  · obtain ⟨ε, εpos, hε⟩ := Metric.mem_nhds_iff.1 hs
    have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
      (F := fun x t => ω t x) (F' := fun x t => ω' t x) (x₀ := x₀) (bound := bound) (Metric.ball_mem_nhds x₀ εpos)
      hmeas hint hmeas'
      (hbound.mono fun t ht x hx => ht x (hε hx)) hbint
      (hdiff.mono fun t ht x hx => ht x (hε hx))
    exact h.const_smul c
