import OMAStatements.S_mo_261373
import Mathlib
open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_261373.main := by
  intro d ν hν
  set M := OMA.S_mo_261373.meanSpace ν with hM
  have hconv : Convex ℝ M := by
    intro x hx y hy a b ha hb hab
    obtain ⟨P, hP1, hPν, hPi, rfl⟩ := hx
    obtain ⟨Q, hQ1, hQν, hQi, rfl⟩ := hy
    have hPi' := hPi.smul_measure (c := ENNReal.ofReal a) ENNReal.ofReal_ne_top
    have hQi' := hQi.smul_measure (c := ENNReal.ofReal b) ENNReal.ofReal_ne_top
    refine ⟨ENNReal.ofReal a • P + ENNReal.ofReal b • Q, ?_, ?_, ?_, ?_⟩
    · constructor
      simp [measure_univ, ← ENNReal.ofReal_add ha hb, hab]
    · intro s hs
      simp [hPν hs, hQν hs]
    · exact hPi'.add_measure hQi'
    · change ∫ x, id x ∂(ENNReal.ofReal a • P + ENNReal.ofReal b • Q) = _
      rw [integral_add_measure hPi' hQi', integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
      rfl
  have hK : Convex ℝ (OMA.S_mo_261373.convexSupport ν) := (convex_convexHull ℝ _).closure
  have hKc : IsClosed (OMA.S_mo_261373.convexSupport ν) := isClosed_closure
  have h1 : M ⊆ OMA.S_mo_261373.convexSupport ν := by
    rintro _ ⟨P, hP1, hPν, hPi, rfl⟩
    refine hK.integral_mem hKc ?_ hPi
    have : ∀ᵐ x ∂ν, x ∈ OMA.S_mo_261373.convexSupport ν :=
      Filter.mem_of_superset (Measure.support_mem_ae (μ := ν)) fun x hx => subset_closure (subset_convexHull ℝ _ hx)
    exact hPν.ae_le this
  have hsupp : ν.support ⊆ closure M := by
    intro x0 hx0
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hpos : 0 < ν (Metric.ball x0 (ε/2)) :=
      (Measure.mem_support_iff_forall x0).1 hx0 _ (Metric.ball_mem_nhds x0 (by positivity))
    obtain ⟨A, hAm, hAs, hA0, hAt⟩ :=
      Measure.exists_subset_measure_lt_top Metric.isOpen_ball.measurableSet hpos
    let P := (ν A)⁻¹ • ν.restrict A
    have hP1 : IsProbabilityMeasure P := ⟨by
      simp [P, Measure.restrict_apply MeasurableSet.univ, ENNReal.inv_mul_cancel hA0.ne' hAt.ne]⟩
    have hPae : ∀ᵐ x ∂P, x ∈ Metric.closedBall x0 (ε/2) := by
      have : ∀ᵐ x ∂ν.restrict A, x ∈ Metric.closedBall x0 (ε/2) :=
        (ae_restrict_mem hAm).mono fun x hx => Metric.ball_subset_closedBall (hAs hx)
      exact Measure.ae_smul_measure this _
    have hPi : Integrable id P :=
      Integrable.of_bound aestronglyMeasurable_id (‖x0‖ + ε/2)
        (hPae.mono fun x hx => norm_le_of_mem_closedBall hx)
    refine ⟨∫ x, x ∂P, ⟨P, hP1, ?_, hPi, rfl⟩, ?_⟩
    · exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
    · have := (convex_closedBall x0 (ε/2)).integral_mem Metric.isClosed_closedBall hPae hPi
      rw [Metric.mem_closedBall] at this
      have : dist x0 (∫ x, x ∂P) ≤ ε / 2 := by rw [dist_comm]; exact this
      linarith
  have h2 : OMA.S_mo_261373.convexSupport ν ⊆ closure M :=
    closure_minimal (convexHull_min hsupp hconv.closure) isClosed_closure
  have h3 : interior (closure M) ⊆ M := by
    rcases (interior (closure M)).eq_empty_or_nonempty with h | h
    · simp [h]
    have hspan : affineSpan ℝ M = ⊤ := by
      have hcl : closure M ⊆ affineSpan ℝ M :=
        closure_minimal (subset_affineSpan ℝ M) (AffineSubspace.closed_of_finiteDimensional _)
      have : affineSpan ℝ (closure M) = ⊤ :=
        (hconv.closure.interior_nonempty_iff_affineSpan_eq_top).1 h
      exact top_unique (this ▸ (affineSpan_le.2 hcl))
    have hint : (interior M).Nonempty := hconv.interior_nonempty_iff_affineSpan_eq_top.2 hspan
    rw [hconv.interior_closure_eq_interior_of_nonempty_interior hint]
    exact interior_subset
  exact ⟨h1, h2, (interior_mono h2).trans h3⟩
