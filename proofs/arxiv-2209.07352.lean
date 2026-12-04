import OMAStatements.S_arxiv_2209_07352

open Set Filter MeasureTheory
open scoped ContDiff Topology Interval

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_07352.main := by
  intro B I hI hzero V hV
  by_cases hnt : I.Nontrivial
  · obtain ⟨a, ha⟩ := hnt.nonempty
    let f : ℝ → ℝ := fun x => V x * x ^ B
    let F : ℝ → ℝ := fun x => ∫ t in a..x, f t
    have hf : ContDiffOn ℝ ∞ f I := hV.mul (contDiff_id.pow B).contDiffOn
    have hF (z : ℝ) (hz : z ∈ I) : HasDerivWithinAt F (f z) I z := by
      let _ : I.OrdConnected := hI
      let _ : TendstoIxxClass Ioc (𝓟 I) (𝓟 I) :=
        tendstoIxxClass_of_subset (fun _ _ => Ioc_subset_Icc_self)
      let _ : intervalIntegral.FTCFilter z (𝓝[I] z) (𝓝[I] z) := {
        toTendstoIxxClass := by
          rw [nhdsWithin]
          exact tendstoIxxClass_inf
        pure_le := pure_le_nhdsWithin hz
        le_nhds := nhdsWithin_le_nhds
        meas_gen := hI.measurableSet.nhdsWithin_isMeasurablyGenerated z }
      exact intervalIntegral.integral_hasDerivWithinAt_right
        ((hf.continuousOn.mono (hI.uIcc_subset ha hz)).intervalIntegrable)
        (hf.continuousOn.stronglyMeasurableAtFilter_nhdsWithin hI.measurableSet z)
        (hf.continuousOn z hz)
    have huniq : UniqueDiffOn ℝ I :=
      uniqueDiffOn_convex hI.convex (hI.convex.nontrivial_iff_nonempty_interior.mp hnt)
    have hFsmooth : ContDiffOn ℝ ∞ F I := by
      apply (contDiffOn_infty_iff_derivWithin huniq).2
      exact ⟨fun z hz => (hF z hz).differentiableWithinAt,
        hf.congr fun z hz => (hF z hz).derivWithin (huniq z hz)⟩
    have hp (z : ℝ) (hz : z ∈ I) : z ^ (B + 1) ≠ 0 :=
      pow_ne_zero _ fun heq => hzero (heq ▸ hz)
    refine ⟨fun z => F z / z ^ (B + 1),
      hFsmooth.div (contDiff_id.pow (B + 1)).contDiffOn hp, ?_⟩
    intro z hz
    exact (hF z hz).congr_of_mem (fun x hx => div_mul_cancel₀ (F x) (hp x hx)) hz
  · refine ⟨fun _ => 0, contDiffOn_const, ?_⟩
    intro z _
    exact HasFDerivWithinAt.of_subsingleton (Set.not_nontrivial_iff.mp hnt)
