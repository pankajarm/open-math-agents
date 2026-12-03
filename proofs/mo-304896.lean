import OMAStatements.S_mo_304896
import Mathlib

namespace OMA.S_mo_304896

open MeasureTheory Filter Topology

noncomputable def clampW (β : ℝ) : ℝ := max 0 (min β 1)

lemma clampW_nonneg (β : ℝ) : 0 ≤ clampW β := le_max_left _ _

lemma clampW_le_one (β : ℝ) : clampW β ≤ 1 := max_le zero_le_one (min_le_right _ _)

lemma clampW_of_mem {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) : clampW β = β := by
  simp [clampW, min_eq_left h1, max_eq_right h0]

lemma continuous_clampW : Continuous clampW :=
  continuous_const.max (continuous_id.min continuous_const)

noncomputable def mixW {X : Type*} [MeasurableSpace X] (β : ℝ) (a b : X) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal (clampW β) • Measure.dirac a + ENNReal.ofReal (1 - clampW β) • Measure.dirac b, by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (clampW_nonneg β) (by linarith [clampW_le_one β])]
    simp⟩

lemma mixW_integral {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (g : X → ℝ) (β : ℝ) (a b : X) :
    ∫ x, g x ∂(mixW β a b : Measure X) = clampW β * g a + (1 - clampW β) * g b := by
  show ∫ x, g x ∂(ENNReal.ofReal (clampW β) • Measure.dirac a +
    ENNReal.ofReal (1 - clampW β) • Measure.dirac b) = _
  have h1 : Integrable g (Measure.dirac a) := integrable_dirac (by simp)
  have h2 : Integrable g (Measure.dirac b) := integrable_dirac (by simp)
  rw [integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
    (h2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (clampW_nonneg β),
    ENNReal.toReal_ofReal (by linarith [clampW_le_one β])]
  simp [smul_eq_mul]

lemma mixW_tendsto {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSingletonClass X] {ι : Type*} {L : Filter ι} {βs : ι → ℝ} {as bs : ι → X}
    {β : ℝ} {a b : X} (hβ : Tendsto βs L (𝓝 β)) (ha : Tendsto as L (𝓝 a))
    (hb : Tendsto bs L (𝓝 b)) :
    Tendsto (fun i => mixW (βs i) (as i) (bs i)) L (𝓝 (mixW β a b)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  simp only [mixW_integral]
  have hc := (continuous_clampW.tendsto β).comp hβ
  have hga := (g.continuous.tendsto a).comp ha
  have hgb := (g.continuous.tendsto b).comp hb
  exact (hc.mul hga).add ((tendsto_const_nhds.sub hc).mul hgb)

lemma zero_set_closed {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : X → ℝ)
    (hS : IsClosed {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0}) :
    IsClosed {x | f x = 0} := by
  refine isClosed_of_closure_subset (fun x hx => ?_)
  obtain ⟨z, hzZ, hz⟩ := mem_closure_iff_seq_limit.1 hx
  have ht : Tendsto (fun n => mixW 1 (z n) x) atTop (𝓝 (mixW 1 x x)) :=
    mixW_tendsto tendsto_const_nhds hz tendsto_const_nhds
  have hmem := hS.mem_of_tendsto ht (Eventually.of_forall fun n => by
    show ∫ y, f y ∂(mixW 1 (z n) x : Measure X) = 0
    rw [mixW_integral, clampW_of_mem zero_le_one le_rfl]
    have : f (z n) = 0 := hzZ n
    simp [this])
  have hm : ∫ y, f y ∂(mixW 1 x x : Measure X) = 0 := hmem
  rw [mixW_integral, clampW_of_mem zero_le_one le_rfl] at hm
  show f x = 0
  simpa using hm

lemma closed_of_nonneg {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (f : X → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B)
    (hpos : ∀ x, 0 ≤ f x) (hZ : IsClosed {x | f x = 0}) :
    IsClosed {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} := by
  obtain ⟨g, hg0, hg⟩ : ∃ g : C(X, ℝ), (∀ x, 0 ≤ g x) ∧ ∀ x, g x = 0 ↔ f x = 0 := by
    by_cases hne : {x | f x = 0}.Nonempty
    · refine ⟨⟨fun x => Metric.infDist x {x | f x = 0}, Metric.continuous_infDist_pt _⟩,
        fun x => Metric.infDist_nonneg, fun x => ?_⟩
      exact (hZ.mem_iff_infDist_zero hne).symm
    · refine ⟨ContinuousMap.const X 1, fun x => zero_le_one, fun x => ?_⟩
      constructor
      · intro h; simp at h
      · intro h; exact absurd ⟨x, h⟩ hne
  have hset : {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} =
      (fun μ : ProbabilityMeasure X => ∫ x, g x ∂(μ : Measure X)) ⁻¹' {0} := by
    ext μ
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
    have hfi : Integrable f (μ : Measure X) :=
      Integrable.of_bound hf.aestronglyMeasurable B
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hB x)
    have hgi : Integrable g (μ : Measure X) :=
      (BoundedContinuousFunction.mkOfCompact g).integrable (μ : Measure X)
    rw [integral_eq_zero_iff_of_nonneg (fun x => hpos x) hfi,
      integral_eq_zero_iff_of_nonneg (fun x => hg0 x) hgi]
    simp only [Filter.EventuallyEq, Pi.zero_apply]
    exact eventually_congr (ae_of_all _ fun x => (hg x).symm)
  rw [hset]
  exact isClosed_singleton.preimage (ProbabilityMeasure.continuous_integral_continuousMap g)

lemma set_neg {X : Type*} [MeasurableSpace X] [TopologicalSpace X] (f : X → ℝ) :
    {μ : ProbabilityMeasure X | ∫ x, (-f) x ∂(μ : Measure X) = 0} =
      {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} := by
  ext μ
  simp [integral_neg]

lemma core {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (f : X → ℝ)
    (hS : IsClosed {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0})
    (u : ℕ → X) (x0 : X) (c : ℝ) (hu : Tendsto u atTop (𝓝 x0))
    (hfu : Tendsto (fun n => f (u n)) atTop (𝓝 c)) (hc : c ≠ f x0)
    (hnn : ∀ n, 0 ≤ f (u n)) (y : X) (hy : f y < 0) : False := by
  have c0 : 0 ≤ c := ge_of_tendsto' hfu hnn
  set α : ℕ → ℝ := fun n => -f y / (f (u n) - f y) with hα
  set α0 : ℝ := -f y / (c - f y) with hα0
  have hD : ∀ n, 0 < f (u n) - f y := fun n => by linarith [hnn n]
  have hD0 : 0 < c - f y := by linarith
  have hαmem : ∀ n, 0 ≤ α n ∧ α n ≤ 1 := fun n => by
    refine ⟨div_nonneg (by linarith) (hD n).le, ?_⟩
    rw [div_le_one (hD n)]; linarith [hnn n]
  have hα0mem : 0 < α0 ∧ α0 ≤ 1 := by
    refine ⟨div_pos (by linarith) hD0, ?_⟩
    rw [div_le_one hD0]; linarith
  have hαt : Tendsto α atTop (𝓝 α0) :=
    tendsto_const_nhds.div (hfu.sub tendsto_const_nhds) hD0.ne'
  have ht : Tendsto (fun n => mixW (α n) (u n) y) atTop (𝓝 (mixW α0 x0 y)) :=
    mixW_tendsto hαt hu tendsto_const_nhds
  have hmem := hS.mem_of_tendsto ht (Eventually.of_forall fun n => by
    show ∫ z, f z ∂(mixW (α n) (u n) y : Measure X) = 0
    rw [mixW_integral, clampW_of_mem (hαmem n).1 (hαmem n).2, hα]
    have := (hD n).ne'
    field_simp
    ring)
  have hm : ∫ z, f z ∂(mixW α0 x0 y : Measure X) = 0 := hmem
  rw [mixW_integral, clampW_of_mem hα0mem.1.le hα0mem.2] at hm
  have e : α0 * (c - f y) = -f y := by rw [hα0]; field_simp
  have : α0 * (f x0 - c) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith [hα0mem.1]
  · exact hc (by linarith)

end OMA.S_mo_304896

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_304896.main := by
  intro X _ _ _ _ f hf hB
  obtain ⟨B, hB⟩ := hB
  constructor
  · intro hS
    by_cases hc : Continuous f
    · exact Or.inl hc
    right
    refine ⟨?_, OMA.S_mo_304896.zero_set_closed f hS⟩
    by_contra hns
    rw [not_or] at hns
    obtain ⟨y1, hy1⟩ : ∃ y, f y < 0 := by
      by_contra h; push Not at h; exact hns.1 h
    obtain ⟨y2, hy2⟩ : ∃ y, 0 < f y := by
      by_contra h; push Not at h; exact hns.2 h
    rw [continuous_iff_continuousAt] at hc
    push Not at hc
    obtain ⟨x0, hx0⟩ := hc
    unfold ContinuousAt at hx0
    rw [tendsto_nhds_iff_seq_tendsto] at hx0
    push Not at hx0
    obtain ⟨u, hu, hfu⟩ := hx0
    rw [Metric.tendsto_atTop] at hfu
    push Not at hfu
    obtain ⟨ε, hε, hN⟩ := hfu
    have hfr : ∃ᶠ n in atTop, ε ≤ dist (f (u n)) (f x0) := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hn, h⟩ := hN N
      exact ⟨n, hn, h⟩
    obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_of_frequently_atTop hfr
    have hbd : Bornology.IsBounded (Metric.closedBall (0 : ℝ) B) := Metric.isBounded_closedBall
    obtain ⟨c, -, ψ, hψ, hcl⟩ := tendsto_subseq_of_bounded hbd
      (x := fun n => f (u (φ n))) (fun n => by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hB _)
    set w : ℕ → X := fun n => u (φ (ψ n)) with hw
    have hwt : Tendsto w atTop (𝓝 x0) :=
      hu.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
    have hfw : Tendsto (fun n => f (w n)) atTop (𝓝 c) := hcl
    have hcne : c ≠ f x0 := by
      intro hce
      have h1 : Tendsto (fun n => dist (f (w n)) (f x0)) atTop (𝓝 (dist c (f x0))) :=
        hfw.dist tendsto_const_nhds
      rw [hce, dist_self] at h1
      have h2 : ε ≤ 0 := ge_of_tendsto' h1 (fun n => hφP (ψ n))
      linarith
    have hor : ∃ᶠ n in atTop, 0 ≤ f (w n) ∨ f (w n) ≤ 0 :=
      Eventually.frequently (Eventually.of_forall fun n => le_total 0 (f (w n)))
    rcases Filter.frequently_or_distrib.1 hor with hp | hp
    · obtain ⟨χ, hχ, hχP⟩ := Filter.extraction_of_frequently_atTop hp
      exact OMA.S_mo_304896.core f hS (fun n => w (χ n)) x0 c
        (hwt.comp hχ.tendsto_atTop) (hfw.comp hχ.tendsto_atTop) hcne hχP y1 hy1
    · obtain ⟨χ, hχ, hχP⟩ := Filter.extraction_of_frequently_atTop hp
      refine OMA.S_mo_304896.core (-f) (by rw [OMA.S_mo_304896.set_neg]; exact hS)
        (fun n => w (χ n)) x0 (-c)
        (hwt.comp hχ.tendsto_atTop) ((hfw.comp hχ.tendsto_atTop).neg) ?_ ?_ y2 ?_
      · intro h; apply hcne; simp only [Pi.neg_apply] at h; linarith
      · intro n; simp only [Pi.neg_apply]; linarith [hχP n]
      · simp only [Pi.neg_apply]; linarith
  · rintro (hc | ⟨hsign | hsign, hZ⟩)
    · have hset : {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} =
          (fun μ : ProbabilityMeasure X => ∫ x, (⟨f, hc⟩ : C(X, ℝ)) x ∂(μ : Measure X)) ⁻¹'
            {0} := rfl
      rw [hset]
      exact isClosed_singleton.preimage
        (ProbabilityMeasure.continuous_integral_continuousMap (⟨f, hc⟩ : C(X, ℝ)))
    · exact OMA.S_mo_304896.closed_of_nonneg f hf B hB hsign hZ
    · rw [← OMA.S_mo_304896.set_neg]
      refine OMA.S_mo_304896.closed_of_nonneg (-f) hf.neg B (fun x => by
        simp only [Pi.neg_apply, abs_neg]; exact hB x) (fun x => by
        simp only [Pi.neg_apply]; linarith [hsign x]) ?_
      have : {x | (-f) x = 0} = {x | f x = 0} := by ext x; simp
      rw [this]; exact hZ
