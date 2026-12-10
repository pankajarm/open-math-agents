import OMAStatements.S_mo_306382
import Mathlib

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_306382.main := by
  intro v hv hv0 U hU hU0 hchar _
  constructor
  · have h2 : ((fderiv ℝ v 0).toLinearMap) ^ 2 = 0 := by
      have := LinearMap.aeval_self_charpoly (fderiv ℝ v 0).toLinearMap
      rw [hchar] at this
      simpa using this
    have e := Module.End.genEigenspace_nat (f := (fderiv ℝ v 0).toLinearMap) (μ := (0 : ℝ))
      (k := 2)
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, e]
    simp [h2]
  · obtain ⟨r, hr, ε, hε, H⟩ :=
      ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt
        (hv.contDiffAt (x := 0)) 0
    refine ⟨U ∩ Metric.ball 0 r, hU.inter Metric.isOpen_ball, ⟨hU0, Metric.mem_ball_self hr⟩,
      Set.inter_subset_left, fun x hx => ?_⟩
    obtain ⟨α, hα0, hα⟩ := H x (Metric.ball_subset_closedBall hx.2)
    refine ⟨α, hα0, ?_⟩
    have hI : Set.Ioo (0 - ε) (0 + ε) ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
    have hc : ContinuousAt α 0 := (hα 0 (mem_of_mem_nhds hI)).continuousAt
    have hW : ∀ᶠ t in nhds (0 : ℝ), α t ∈ U ∩ Metric.ball 0 r := by
      apply hc.preimage_mem_nhds
      rw [hα0]
      exact (hU.inter Metric.isOpen_ball).mem_nhds hx
    filter_upwards [hW, hI] with t h1 h2
    exact ⟨h1, hα t h2⟩
