import OMAStatements.S_arxiv_2605_30499

open MeasureTheory ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30499.main := by
  intro Ω _ μ _ V β hβ
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hβ
  obtain ⟨δ, hδ_pos, hball⟩ := hβ
  set ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_lt : ε < δ := half_lt_self hδ_pos
  have hplus_mem : β + ε ∈ integrableExpSet (fun ω => -V ω) μ := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    have : β + ε - β = ε := by ring
    rw [this, abs_of_pos hε_pos]
    exact hε_lt
  have hminus_mem : β - ε ∈ integrableExpSet (fun ω => -V ω) μ := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    have : β - ε - β = -ε := by ring
    rw [this, abs_neg, abs_of_pos hε_pos]
    exact hε_lt
  have hplus_int : Integrable (fun ω => Real.exp ((β + ε) * -V ω)) μ := hplus_mem
  have hminus_int : Integrable (fun ω => Real.exp ((β - ε) * -V ω)) μ := hminus_mem
  have hV_am : AEMeasurable (fun ω => -V ω) μ := by
    by_cases hne : β + ε ≠ 0
    · have h1 : AEMeasurable (fun ω => Real.log (Real.exp ((β + ε) * -V ω)) / (β + ε)) μ :=
        (Real.measurable_log.comp_aemeasurable hplus_int.aestronglyMeasurable.aemeasurable).div_const _
      have heq : (fun ω => Real.log (Real.exp ((β + ε) * -V ω)) / (β + ε)) = fun ω => -V ω := by
        funext ω
        rw [Real.log_exp, mul_div_cancel_left₀ _ hne]
      rwa [heq] at h1
    · push_neg at hne
      have hne2 : β - ε ≠ 0 := by linarith
      have h1 : AEMeasurable (fun ω => Real.log (Real.exp ((β - ε) * -V ω)) / (β - ε)) μ :=
        (Real.measurable_log.comp_aemeasurable hminus_int.aestronglyMeasurable.aemeasurable).div_const _
      have heq : (fun ω => Real.log (Real.exp ((β - ε) * -V ω)) / (β - ε)) = fun ω => -V ω := by
        funext ω
        rw [Real.log_exp, mul_div_cancel_left₀ _ hne2]
      rwa [heq] at h1
  have hdom : Integrable (fun ω => ε⁻¹ * (Real.exp ((β + ε) * -V ω) + Real.exp ((β - ε) * -V ω))) μ :=
    (hplus_int.add hminus_int).const_mul ε⁻¹
  have hasm : AEStronglyMeasurable
      (fun ω => Real.exp (-V ω) ^ β * |Real.log (Real.exp (-V ω))|) μ := by
    have h1 : AEMeasurable (fun ω => Real.exp (-V ω)) μ := Real.measurable_exp.comp_aemeasurable hV_am
    have h2 : AEMeasurable (fun ω => Real.exp (-V ω) ^ β) μ :=
      h1.pow_const β
    have h3 : AEMeasurable (fun ω => |Real.log (Real.exp (-V ω))|) μ :=
      (Real.measurable_log.comp_aemeasurable h1).abs
    exact (h2.mul h3).aestronglyMeasurable
  refine hdom.mono' hasm (Filter.Eventually.of_forall fun ω => ?_)
  set x : ℝ := -V ω
  have hpow : Real.exp x ^ β = Real.exp (β * x) := by
    rw [← Real.exp_mul, mul_comm]
  rw [hpow, Real.log_exp, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
  have habs_le : ε * |x| ≤ Real.exp (ε * x) + Real.exp (-ε * x) := by
    have h1 : ε * x ≤ Real.exp (ε * x) + Real.exp (-ε * x) := by
      have := Real.add_one_le_exp (ε * x)
      have := Real.exp_pos (-ε * x)
      linarith
    have h2 : -(ε * x) ≤ Real.exp (ε * x) + Real.exp (-ε * x) := by
      have := Real.add_one_le_exp (-ε * x)
      have := Real.exp_pos (ε * x)
      linarith
    have h3 : |ε * x| ≤ Real.exp (ε * x) + Real.exp (-ε * x) := abs_le.mpr ⟨by linarith, h1⟩
    rwa [abs_mul, abs_of_pos hε_pos] at h3
  have hx_le : |x| ≤ ε⁻¹ * (Real.exp (ε * x) + Real.exp (-ε * x)) := by
    calc |x| = ε⁻¹ * (ε * |x|) := by field_simp [hε_pos.ne']
      _ ≤ ε⁻¹ * (Real.exp (ε * x) + Real.exp (-ε * x)) :=
        mul_le_mul_of_nonneg_left habs_le (inv_nonneg.mpr hε_pos.le)
  calc Real.exp (β * x) * |x|
      ≤ Real.exp (β * x) * (ε⁻¹ * (Real.exp (ε * x) + Real.exp (-ε * x))) :=
        mul_le_mul_of_nonneg_left hx_le (Real.exp_pos _).le
    _ = ε⁻¹ * (Real.exp (β * x) * Real.exp (ε * x) + Real.exp (β * x) * Real.exp (-ε * x)) := by ring
    _ = ε⁻¹ * (Real.exp ((β + ε) * x) + Real.exp ((β - ε) * x)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2 <;> ring
