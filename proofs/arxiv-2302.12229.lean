import OMAStatements.S_arxiv_2302_12229
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2302_12229 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_12229.main := by
  intro Ω _ μ _ Y hfinite
  set g := complexMGF Y μ with hg
  have hU : {z : ℂ | z.re ∈ interior (integrableExpSet Y μ)} ∈ nhds (0 : ℂ) :=
    (isOpen_interior.preimage Complex.continuous_re).mem_nhds (by simpa using hfinite)
  have hA : AnalyticOnNhd ℂ g {z : ℂ | z.re ∈ interior (integrableExpSet Y μ)} :=
    analyticOnNhd_complexMGF
  have hg0 : g 0 = 1 := by
    have h := complexMGF_ofReal (X := Y) (μ := μ) 0
    simp only [mgf_zero, Complex.ofReal_zero, Complex.ofReal_one] at h
    exact h
  have hcont : ContinuousAt g 0 := (hA 0 (mem_of_mem_nhds hU)).continuousAt
  have hslit : ∀ᶠ z in nhds (0 : ℂ), g z ∈ Complex.slitPlane :=
    hcont.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by rw [hg0]; exact Complex.one_mem_slitPlane))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hslit.and hU)
  have hAn : AnalyticOnNhd ℂ (complexCGF Y μ) (Metric.ball 0 ε) := by
    intro z hz
    exact (hA z (hball z hz).2).clog (hball z hz).1
  refine ⟨ε, hε, hAn, fun z hz => ?_⟩
  have h := Complex.hasSum_taylorSeries_on_ball hAn.differentiableOn hz
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  have hf0 : complexCGF Y μ 0 = 0 := by
    simp only [complexCGF]
    rw [← hg, hg0, Complex.log_one]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
    pow_zero, one_smul, iteratedDeriv_zero, hf0, sub_zero] at h1
  convert h1 using 1
  all_goals first
    | rfl
    | (funext n
       simp only [smul_eq_mul]
       field_simp)
