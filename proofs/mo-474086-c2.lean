import OMAStatements.S_mo_474086_c2
import Mathlib

namespace P474086
open MeasureTheory OMA.S_mo_474086_c2

instance : BorelSpace ℝˣ := ⟨by
  have h : (inferInstance : TopologicalSpace ℝˣ) = TopologicalSpace.induced Units.val inferInstance :=
    (Units.isEmbedding_val₀ (G₀ := ℝ)).eq_induced
  change MeasurableSpace.comap Units.val _ = @borel ℝˣ inferInstance
  rw [h, borel_comap, BorelSpace.measurable_eq (α := ℝ)]⟩

lemma abs_pos' (g : ℝˣ) : 0 < |(g : ℝ)| := abs_pos.2 g.ne_zero

lemma cpow_eq (g : ℝˣ) (s : ℂ) : ((|(g : ℝ)| : ℝ) : ℂ) ^ s = Complex.exp (Real.log |(g : ℝ)| * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (abs_pos' g).ne'), Complex.ofReal_log (abs_pos' g).le]

lemma log_cont : Continuous (fun g : ℝˣ => Real.log |(g : ℝ)|) :=
  (Units.continuous_val.abs).log fun g => (abs_pos' g).ne'

/-- The general fact: a continuous compactly supported `h` on `ℝˣ` gives an entire integral. -/
lemma entire (μ : Measure ℝˣ) [μ.IsHaarMeasure] (h : ℝˣ → ℂ) (hc : Continuous h) (hs : HasCompactSupport h) :
    (∀ s : ℂ, Integrable (fun g => h g * ((|(g : ℝ)| : ℝ) : ℂ) ^ s) μ) ∧
    Differentiable ℂ (fun s : ℂ => ∫ g, h g * ((|(g : ℝ)| : ℝ) : ℂ) ^ s ∂μ) := by
  simp only [cpow_eq]
  have hl : Continuous (fun g : ℝˣ => ((Real.log |(g : ℝ)| : ℝ) : ℂ)) := Complex.continuous_ofReal.comp log_cont
  have hF (s : ℂ) : Continuous (fun g : ℝˣ => h g * Complex.exp (Real.log |(g : ℝ)| * s)) :=
    hc.mul (hl.mul continuous_const).cexp
  have hI (s : ℂ) : Integrable (fun g : ℝˣ => h g * Complex.exp (Real.log |(g : ℝ)| * s)) μ :=
    (hF s).integrable_of_hasCompactSupport hs.mul_right
  refine ⟨hI, fun s => ?_⟩
  have hF' (s : ℂ) : Continuous
      (fun g : ℝˣ => h g * (Complex.exp (Real.log |(g : ℝ)| * s) * (Real.log |(g : ℝ)| : ℝ))) :=
    hc.mul ((hl.mul continuous_const).cexp.mul hl)
  have hjoint : Continuous (fun q : ℂ × ℝˣ =>
      h q.2 * (Complex.exp (Real.log |(q.2 : ℝ)| * q.1) * (Real.log |(q.2 : ℝ)| : ℝ))) :=
    (hc.comp continuous_snd).mul ((((hl.comp continuous_snd).mul continuous_fst).cexp).mul (hl.comp continuous_snd))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall s 1).prod hs).exists_bound_of_continuousOn hjoint.continuousOn
  have hKm : MeasurableSet (tsupport h) := (isClosed_tsupport h).measurableSet
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.closedBall s 1)
    (bound := (tsupport h).indicator fun _ => C)
    (F' := fun s g => h g * (Complex.exp (Real.log |(g : ℝ)| * s) * (Real.log |(g : ℝ)| : ℝ)))
    (Metric.closedBall_mem_nhds s one_pos)
    (Filter.Eventually.of_forall fun s => (hI s).aestronglyMeasurable) (hI s)
    ((hF' s).integrable_of_hasCompactSupport hs.mul_right).aestronglyMeasurable ?_ ?_ ?_).2).differentiableAt
  · refine Filter.Eventually.of_forall fun g t ht => ?_
    by_cases hg : g ∈ tsupport h
    · rw [Set.indicator_of_mem hg]; exact hC (t, g) ⟨ht, hg⟩
    · rw [Set.indicator_of_notMem hg, image_eq_zero_of_notMem_tsupport hg]; simp
  · exact (integrable_indicator_iff hKm).2 (integrableOn_const hs.isCompact.measure_lt_top.ne)
  · refine Filter.Eventually.of_forall fun g t _ => ?_
    have h1 : HasDerivAt (fun t : ℂ => (Real.log |(g : ℝ)| : ℂ) * t) (Real.log |(g : ℝ)| : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul ((Real.log |(g : ℝ)| : ℝ) : ℂ)
    exact h1.cexp.const_mul (h g)

end P474086

open P474086 MeasureTheory OMA.S_mo_474086_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_474086_c2.main := by
  intro μ _ χ χ' hχ hχ' s₀
  let q : ℝˣ → ℂ := fun g => (χ g : ℂ) * (χ' g : ℂ) * ((|(g : ℝ)| : ℝ) : ℂ) ^ s₀
  have hχc : Continuous (fun g => (χ g : ℂ) * (χ' g : ℂ)) :=
    (Units.continuous_val.comp hχ).mul (Units.continuous_val.comp hχ')
  have hq : Continuous q := by
    refine hχc.mul ?_
    simp only [cpow_eq]
    exact ((Complex.continuous_ofReal.comp log_cont).mul continuous_const).cexp
  have hq1 : q 1 = 1 := by simp [q]
  -- a neighbourhood of 1 on which Re q > 1/2
  have hU : {g : ℝˣ | 1 / 2 < (q g).re} ∈ nhds (1 : ℝˣ) :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp hq)).mem_nhds (by
      change 1 / 2 < (q 1).re; rw [hq1]; norm_num)
  rw [(Units.isEmbedding_val₀ (G₀ := ℝ)).nhds_eq_comap, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  let ρ := min r (1 / 2) / 2
  have hρ : 0 < ρ := by positivity
  have hρr : 2 * ρ ≤ r := by simp only [ρ]; linarith [min_le_left r (1 / 2)]
  have hρ2 : 2 * ρ ≤ 1 / 2 := by simp only [ρ]; linarith [min_le_right r (1 / 2)]
  let b : ContDiffBump (1 : ℝ) := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  have hbs : HasCompactSupport (fun x => ((b x : ℝ) : ℂ)) := b.hasCompactSupport.comp_left Complex.ofReal_zero
  let Φ : SchwartzMap ℝ ℂ := hbs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hΦ (x : ℝ) : Φ x = ((b x : ℝ) : ℂ) := rfl
  have hbc : Continuous (fun g : ℝˣ => b (g : ℝ)) := b.continuous.comp Units.continuous_val
  have hsupp : HasCompactSupport (fun g : ℝˣ => b (g : ℝ)) := by
    have hK : IsCompact (Units.val ⁻¹' Metric.closedBall (1 : ℝ) ρ : Set ℝˣ) := by
      rw [(Units.isEmbedding_val₀ (G₀ := ℝ)).isCompact_iff, Set.image_preimage_eq_of_subset]
      · exact isCompact_closedBall _ _
      · intro x hx
        have : x ≠ 0 := by
          rintro rfl
          rw [Metric.mem_closedBall, Real.dist_eq] at hx
          norm_num at hx; linarith
        exact ⟨Units.mk0 x this, rfl⟩
    refine HasCompactSupport.intro hK fun g hg => ?_
    refine b.zero_of_le_dist ?_
    have : ¬ dist (g : ℝ) 1 ≤ ρ := hg
    exact (not_le.1 this).le
  let h : ℝˣ → ℂ := fun g => (χ g : ℂ) * (χ' g : ℂ) * Φ (g : ℝ)
  have hh : Continuous h := hχc.mul (Complex.continuous_ofReal.comp hbc)
  have hhs : HasCompactSupport h := (hsupp.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).mul_left
  obtain ⟨h1, h2⟩ := entire μ h hh hhs
  refine ⟨Φ, h1, h2, fun h0 => ?_⟩
  have e0 : ∫ g, integrand χ χ' Φ s₀ g ∂μ = ∫ g, ((b (g : ℝ) : ℝ) : ℂ) * q g ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only [integrand, hΦ, q]; ring
  have hint : Integrable (fun g : ℝˣ => ((b (g : ℝ) : ℝ) : ℂ) * q g) μ :=
    ((Complex.continuous_ofReal.comp hbc).mul hq).integrable_of_hasCompactSupport
      (hsupp.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).mul_right
  rw [e0] at h0
  have hre : ∫ g : ℝˣ, (((b (g : ℝ) : ℝ) : ℂ) * q g).re ∂μ = 0 := by
    have := integral_re hint
    simp only [RCLike.re_eq_complex_re] at this
    rw [this, h0]; rfl
  have hbint : Integrable (fun g : ℝˣ => b (g : ℝ)) μ := hbc.integrable_of_hasCompactSupport hsupp
  have hpos : 0 < ∫ g : ℝˣ, b (g : ℝ) ∂μ :=
    hbc.integral_pos_of_hasCompactSupport_nonneg_nonzero hsupp (fun _ => b.nonneg) (x := 1) (by
      have : b ((1 : ℝˣ) : ℝ) = 1 := b.one_of_mem_closedBall (by simpa using b.rIn_pos.le)
      rw [this]; exact one_ne_zero)
  have hle : ∫ g : ℝˣ, 1 / 2 * b (g : ℝ) ∂μ ≤ ∫ g : ℝˣ, (((b (g : ℝ) : ℝ) : ℂ) * q g).re ∂μ := by
    refine integral_mono (hbint.const_mul _) hint.re fun g => ?_
    change 1 / 2 * b (g : ℝ) ≤ (((b (g : ℝ) : ℝ) : ℂ) * q g).re
    rw [Complex.re_ofReal_mul]
    by_cases hg : dist (g : ℝ) 1 < ρ
    · have : 1 / 2 < (q g).re := hVU (hrV (Metric.mem_ball.2 (by rw [Units.val_one]; linarith)))
      have := b.nonneg (x := (g : ℝ))
      nlinarith
    · rw [b.zero_of_le_dist (not_lt.1 hg)]; simp
  rw [hre, integral_const_mul] at hle
  linarith
