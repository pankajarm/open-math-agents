import OMAStatements.S_mo_435482
import Mathlib

open MeasureTheory Filter Topology

namespace OMA.W229

lemma step_bounds (δ : ℝ) (hδ : 0 < δ) (y : ℝ) (hy : 0 ≤ y) (N : ℕ) :
    min (y - δ) (N * δ) ≤ ∑ k ∈ Finset.range N, (if ((k : ℝ) + 1) * δ < y then δ else 0) ∧
    ∑ k ∈ Finset.range N, (if ((k : ℝ) + 1) * δ < y then δ else 0) ≤ min ((N : ℝ) * δ) y := by
  induction N with
  | zero => simp [hy]
  | succ N ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Finset.sum_range_succ]
    push_cast
    by_cases h : ((N : ℝ) + 1) * δ < y
    · rw [if_pos h]
      constructor
      · have : (N : ℝ) * δ ≤ min (y - δ) (N * δ) := by
          apply le_min _ le_rfl; nlinarith
        have h3 := this.trans ih1
        have h4 : min (y - δ) (((N : ℝ) + 1) * δ) ≤ ((N : ℝ) + 1) * δ := min_le_right _ _
        nlinarith
      · have := ih2.trans (min_le_left _ _)
        apply le_min <;> nlinarith
    · rw [if_neg h, add_zero]
      push Not at h
      constructor
      · refine le_trans ?_ ih1
        apply le_min (min_le_left _ _)
        exact (min_le_left _ _).trans (by nlinarith)
      · apply ih2.trans
        apply min_le_min_right
        nlinarith

lemma sum_ev {D ι : Type*} (L : Filter D) (s : Finset ι) (a : ι → ℝ) (b : ι → D → ℝ)
    (h : ∀ k ∈ s, ∀ η > 0, ∀ᶠ d in L, a k - η < b k d) :
    ∀ η > 0, ∀ᶠ d in L, ∑ k ∈ s, a k - η < ∑ k ∈ s, b k d := by
  classical
  induction s using Finset.induction_on with
  | empty => intro η hη; exact Eventually.of_forall (fun d => by simp; linarith)
  | insert k s hk ih =>
    intro η hη
    have h1 := h k (Finset.mem_insert_self k s) (η / 2) (by linarith)
    have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) (η / 2) (by linarith)
    filter_upwards [h1, h2] with d hd1 hd2
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    linarith

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

lemma lemA {D : Type*} (L : Filter D) (μs : D → Measure E) [∀ d, IsProbabilityMeasure (μs d)]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (h4 : ∀ U, IsOpen U → ∀ η > 0, ∀ᶠ d in L, μ.real U - η < (μs d).real U)
    (g : E → ℝ) (hg : LowerSemicontinuous g) (g0 : ∀ x, 0 ≤ g x) (M : ℝ) (gM : ∀ x, g x ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in L, ∫ x, g x ∂μ - ε < ∫ x, g x ∂(μs d) := by
  set δ := ε / 2 with hδdef
  have hδ : 0 < δ := by positivity
  set N := ⌈M / δ⌉₊
  have hN : M ≤ N * δ := by
    have := Nat.le_ceil (M / δ)
    rwa [div_le_iff₀ hδ] at this
  let G : ℕ → Set E := fun k => {x | ((k : ℝ) + 1) * δ < g x}
  have hGo : ∀ k, IsOpen (G k) := fun k => hg.isOpen_preimage _
  let S : E → ℝ := fun x => ∑ k ∈ Finset.range N, (G k).indicator (fun _ => δ) x
  have hS : ∀ x, S x = ∑ k ∈ Finset.range N, (if ((k : ℝ) + 1) * δ < g x then δ else 0) := by
    intro x
    simp only [S, Set.indicator, G, Set.mem_ofPred_eq]
  have hSlo : ∀ x, g x - δ ≤ S x := by
    intro x
    rw [hS]
    refine le_trans ?_ (step_bounds δ hδ (g x) (g0 x) N).1
    apply le_min le_rfl
    linarith [gM x]
  have hShi : ∀ x, S x ≤ g x := by
    intro x
    rw [hS]
    exact (step_bounds δ hδ (g x) (g0 x) N).2.trans (min_le_right _ _)
  have hgm : Measurable g := hg.measurable
  have hgi : ∀ ν : Measure E, IsProbabilityMeasure ν → Integrable g ν := by
    intro ν _
    refine Integrable.of_bound hgm.aestronglyMeasurable M (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (g0 x)]
    exact gM x
  have hSi : ∀ ν : Measure E, IsProbabilityMeasure ν → ∀ k,
      Integrable ((G k).indicator (fun _ => δ)) ν := by
    intro ν _ k
    exact (integrable_const δ).indicator (hGo k).measurableSet
  have hSint : ∀ ν : Measure E, IsProbabilityMeasure ν →
      ∫ x, S x ∂ν = ∑ k ∈ Finset.range N, ν.real (G k) * δ := by
    intro ν hν
    simp only [S]
    rw [integral_finsetSum _ (fun k _ => hSi ν hν k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_indicator_const _ (hGo k).measurableSet, smul_eq_mul]
  have hSI : ∀ ν : Measure E, IsProbabilityMeasure ν → Integrable S ν := by
    intro ν hν
    exact integrable_finsetSum _ (fun k _ => hSi ν hν k)
  -- upper bound for μ
  have hμ : ∫ x, g x ∂μ ≤ ∑ k ∈ Finset.range N, μ.real (G k) * δ + δ := by
    rw [← hSint μ inferInstance]
    have : ∫ x, g x ∂μ ≤ ∫ x, (S x + δ) ∂μ :=
      integral_mono (hgi μ inferInstance) ((hSI μ inferInstance).add (integrable_const δ))
        (fun x => by linarith [hSlo x])
    rw [integral_add (hSI μ inferInstance) (integrable_const δ)] at this
    simpa using this
  have hev := sum_ev L (Finset.range N) (fun k => μ.real (G k) * δ)
    (fun k d => (μs d).real (G k) * δ) (fun k _ η hη => by
      filter_upwards [h4 (G k) (hGo k) (η / δ) (by positivity)] with d hd
      have := mul_lt_mul_of_pos_right hd hδ
      rw [sub_mul, div_mul_cancel₀ _ hδ.ne'] at this
      exact this) (ε / 2) (by positivity)
  filter_upwards [hev] with d hd
  have h2 : ∑ k ∈ Finset.range N, (μs d).real (G k) * δ ≤ ∫ x, g x ∂(μs d) := by
    rw [← hSint (μs d) inferInstance]
    exact integral_mono (hSI _ inferInstance) (hgi _ inferInstance) hShi
  linarith

lemma liminf_of_ev {D : Type*} (L : Filter D) (u : D → ENNReal) (a : ENNReal)
    (h : ∀ r < a, ∀ᶠ d in L, r < u d) : a ≤ liminf u L := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨r, hcr, hra⟩ := exists_between hc
  refine lt_of_lt_of_le hcr ?_
  exact le_liminf_of_le (by isBoundedDefault) ((h r hra).mono fun d hd => hd.le)

lemma ev_of_liminf {D : Type*} (L : Filter D) (μs : D → Measure E) [∀ d, IsProbabilityMeasure (μs d)]
    (μ : Measure E) [IsProbabilityMeasure μ] (U : Set E)
    (h : μ U ≤ liminf (fun d => μs d U) L) :
    ∀ η > 0, ∀ᶠ d in L, μ.real U - η < (μs d).real U := by
  intro η hη
  by_cases hneg : μ.real U - η < 0
  · exact Eventually.of_forall fun d => hneg.trans_le measureReal_nonneg
  push Not at hneg
  have hlt : ENNReal.ofReal (μ.real U - η) < μ U := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ U)]
    rw [ENNReal.ofReal_lt_ofReal_iff (by rw [← measureReal_def]; linarith)]
    rw [← measureReal_def]; linarith
  filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le h)] with d hd
  rw [ENNReal.ofReal_lt_iff_lt_toReal hneg (measure_ne_top _ _)] at hd
  exact hd

end OMA.W229

open OMA.W229 in
theorem OMA.solution : type_of% @OMA.S_mo_435482.main := by
  intro E _ _ _ D _ _ _ μs μ
  have key1 : @Tendsto D (ProbabilityMeasure E) μs atTop
      (@nhds (ProbabilityMeasure E) (OMA.S_mo_435482.tau E) μ) ↔
      ∀ f : BoundedContinuousFunction E ℝ, Tendsto (fun d => ∫ x, f x ∂(μs d : Measure E)) atTop
        (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
    simp only [OMA.S_mo_435482.tau, nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff]
    rfl
  have h4ev : (∀ U : Set E, IsOpen U → (μ : Measure E) U ≤ liminf (fun d => (μs d : Measure E) U) atTop) →
      ∀ U, IsOpen U → ∀ η > 0, ∀ᶠ d in atTop, (μ : Measure E).real U - η < (μs d : Measure E).real U :=
    fun h U hU => ev_of_liminf atTop (fun d => (μs d : Measure E)) (μ : Measure E) U (h U hU)
  tfae_have 1 → 2 := by
    intro h f ⟨C, hC⟩ ⟨K, hK⟩
    let F : BoundedContinuousFunction E ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨f, hK.continuous⟩ (2 * C) (fun x y => by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        have := abs_sub (f x) (f y)
        linarith [hC x, hC y])
    exact (key1.mp h) F
  tfae_have 2 → 4 := by
    intro h U hU
    apply liminf_of_ev
    intro r hr
    have hF : IsClosed Uᶜ := hU.isClosed_compl
    have hrt : r ≠ ⊤ := ne_top_of_lt hr
    have hrU : r.toReal < (μ : Measure E).real U := by
      rw [measureReal_def]
      exact ENNReal.toReal_strict_mono (measure_ne_top _ _) hr
    have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have lim := tendsto_integral_thickenedIndicator_of_isClosed (μ : Measure E) hF hδ
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcompl := measureReal_add_measureReal_compl (μ := (μ : Measure E)) hU.measurableSet
    simp only [probReal_univ] at hcompl
    have lim2 : Tendsto (fun n : ℕ => 1 - ∫ x, (thickenedIndicator (hδ n) Uᶜ x : ℝ) ∂(μ : Measure E))
        atTop (𝓝 ((μ : Measure E).real U)) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub lim
      rwa [show (1 : ℝ) - (μ : Measure E).real Uᶜ = (μ : Measure E).real U by linarith] at this
    obtain ⟨M, hM⟩ := (lim2.eventually (lt_mem_nhds hrU)).exists
    let f : E → ℝ := fun x => 1 - (thickenedIndicator (hδ M) Uᶜ x : ℝ)
    have hint : ∀ ν : Measure E, IsProbabilityMeasure ν →
        ∫ x, f x ∂ν = 1 - ∫ x, (thickenedIndicator (hδ M) Uᶜ x : ℝ) ∂ν := by
      intro ν _
      simp only [f]
      rw [integral_sub (integrable_const _) (integrable_thickenedIndicator _ _)]
      simp
    have hb : ∃ C : ℝ, ∀ x, |f x| ≤ C := ⟨1, fun x => by
      simp only [f]
      have h1 := thickenedIndicator_le_one (hδ M) Uᶜ x
      have h0 : (0 : ℝ) ≤ (thickenedIndicator (hδ M) Uᶜ x : ℝ) := NNReal.coe_nonneg _
      have h1' : (thickenedIndicator (hδ M) Uᶜ x : ℝ) ≤ 1 := by exact_mod_cast h1
      rw [abs_le]; constructor <;> linarith⟩
    have hl : ∃ K, LipschitzWith K f := ⟨(1 / ((M : ℝ) + 1)).toNNReal⁻¹,
      LipschitzWith.of_dist_le_mul fun x y => by
        have := (lipschitzWith_thickenedIndicator (hδ M) Uᶜ).dist_le_mul x y
        simp only [f, Real.dist_eq]
        rw [NNReal.dist_eq] at this
        rw [show (1 - (thickenedIndicator (hδ M) Uᶜ x : ℝ)) - (1 - thickenedIndicator (hδ M) Uᶜ y)
          = -((thickenedIndicator (hδ M) Uᶜ x : ℝ) - thickenedIndicator (hδ M) Uᶜ y) by ring,
          abs_neg]
        exact this⟩
    have hconv := h f hb hl
    rw [hint _ inferInstance] at hconv
    filter_upwards [hconv.eventually (lt_mem_nhds hM)] with d hd
    have hle : ∫ x, f x ∂(μs d : Measure E) ≤ (μs d : Measure E).real U := by
      rw [← integral_indicator_one hU.measurableSet]
      refine integral_mono ?_ ((integrable_const (1 : ℝ)).indicator hU.measurableSet) ?_
      · exact (integrable_const _).sub (integrable_thickenedIndicator _ _)
      · intro x
        by_cases hx : x ∈ U
        · simp only [f, Set.indicator_of_mem hx, Pi.one_apply]
          have : (0 : ℝ) ≤ (thickenedIndicator (hδ M) Uᶜ x : ℝ) := NNReal.coe_nonneg _
          linarith
        · simp only [f, Set.indicator_of_notMem hx]
          rw [thickenedIndicator_one (hδ M) Uᶜ (Set.mem_compl hx)]
          simp
    have := hd.trans_le hle
    rw [measureReal_def] at this
    rw [← ENNReal.ofReal_toReal hrt]
    rwa [ENNReal.ofReal_lt_iff_lt_toReal ENNReal.toReal_nonneg (measure_ne_top _ _)]
  tfae_have 4 → 1 := by
    intro h
    have h4 := h4ev h
    rw [key1]
    intro f
    rw [Metric.tendsto_nhds]
    intro ε hε
    set C := ‖f‖
    have hfC : ∀ x, |f x| ≤ C := fun x => by
      rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x
    have hfi : ∀ ν : Measure E, IsProbabilityMeasure ν → Integrable f ν := fun ν _ =>
      f.integrable ν
    have A1 := lemA atTop (fun d => (μs d : Measure E)) (μ : Measure E) h4 (fun x => f x + C)
      (f.continuous.add continuous_const).lowerSemicontinuous
      (fun x => by linarith [(abs_le.mp (hfC x)).1]) (2 * C)
      (fun x => by linarith [(abs_le.mp (hfC x)).2]) ε hε
    have A2 := lemA atTop (fun d => (μs d : Measure E)) (μ : Measure E) h4 (fun x => C - f x)
      (continuous_const.sub f.continuous).lowerSemicontinuous
      (fun x => by linarith [(abs_le.mp (hfC x)).2]) (2 * C)
      (fun x => by linarith [(abs_le.mp (hfC x)).1]) ε hε
    filter_upwards [A1, A2] with d h1 h2
    rw [integral_add (hfi _ inferInstance) (integrable_const _),
      integral_add (hfi _ inferInstance) (integrable_const _)] at h1
    rw [integral_sub (integrable_const _) (hfi _ inferInstance),
      integral_sub (integrable_const _) (hfi _ inferInstance)] at h2
    simp only [integral_const, probReal_univ, one_smul] at h1 h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  tfae_have 4 → 3 := by
    intro h f hf c hc
    have h4 := h4ev h
    set g : E → ℝ := fun x => f x - c with hgdef
    have hg : LowerSemicontinuous g := by
      intro x y hy
      have := hf x (y + c) (by simp only [g] at hy; linarith)
      exact this.mono fun z hz => by simp only [g]; linarith
    have g0 : ∀ x, 0 ≤ g x := fun x => by simp only [g]; linarith [hc x]
    apply liminf_of_ev
    intro r hr
    let gN : ℕ → E → ℝ := fun N x => min (g x) N
    have hgN : ∀ N : ℕ, LowerSemicontinuous (gN N) := fun N =>
      hg.inf (continuous_const.lowerSemicontinuous)
    have hgN0 : ∀ N x, 0 ≤ gN N x := fun N x => le_min (g0 x) (Nat.cast_nonneg N)
    have hgNM : ∀ N x, gN N x ≤ N := fun N x => min_le_right _ _
    have hgNi : ∀ (ν : Measure E), IsProbabilityMeasure ν → ∀ N, Integrable (gN N) ν := by
      intro ν _ N
      refine Integrable.of_bound (hgN N).measurable.aestronglyMeasurable N (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hgN0 N x)]
      exact hgNM N x
    have hlin : ∀ (ν : Measure E), IsProbabilityMeasure ν → ∀ N,
        ∫⁻ x, ENNReal.ofReal (gN N x) ∂ν = ENNReal.ofReal (∫ x, gN N x ∂ν) := by
      intro ν hν N
      rw [ofReal_integral_eq_lintegral_ofReal (hgNi ν hν N) (ae_of_all _ (hgN0 N))]
    have mct : Tendsto (fun N : ℕ => ∫⁻ x, ENNReal.ofReal (gN N x) ∂(μ : Measure E)) atTop
        (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂(μ : Measure E))) := by
      apply lintegral_tendsto_of_tendsto_of_monotone
      · intro N; exact (hgN N).measurable.ennreal_ofReal.aemeasurable
      · refine ae_of_all _ fun x => ?_
        intro a b hab
        apply ENNReal.ofReal_le_ofReal
        exact min_le_min_left _ (by exact_mod_cast hab)
      · refine ae_of_all _ fun x => ?_
        apply (ENNReal.continuous_ofReal.tendsto _).comp
        apply tendsto_atTop_of_eventually_const (i₀ := ⌈g x⌉₊)
        intro N hN
        exact min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hN))
    obtain ⟨N, hN⟩ := (mct.eventually (lt_mem_nhds hr)).exists
    rw [hlin _ inferInstance] at hN
    have hrt : r ≠ ⊤ := ne_top_of_lt hr
    have hr' : r.toReal < ∫ x, gN N x ∂(μ : Measure E) := by
      rw [← ENNReal.ofReal_toReal hrt] at hN
      by_contra hcon
      push Not at hcon
      exact absurd hN (not_lt.mpr (ENNReal.ofReal_le_ofReal hcon))
    have A := lemA atTop (fun d => (μs d : Measure E)) (μ : Measure E) h4 (gN N) (hgN N)
      (hgN0 N) N (hgNM N) (∫ x, gN N x ∂(μ : Measure E) - r.toReal) (by linarith)
    filter_upwards [A] with d hd
    have h1 : r.toReal < ∫ x, gN N x ∂(μs d : Measure E) := by linarith
    have h2 : r < ∫⁻ x, ENNReal.ofReal (gN N x) ∂(μs d : Measure E) := by
      rw [hlin _ inferInstance, ← ENNReal.ofReal_toReal hrt]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr h1
    refine h2.trans_le (lintegral_mono fun x => ?_)
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  tfae_have 3 → 4 := by
    intro h U hU
    have := h (U.indicator fun _ => (1 : ℝ)) (hU.lowerSemicontinuous_indicator zero_le_one) 0
      (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    have e : (fun x => ENNReal.ofReal (U.indicator (fun _ => (1 : ℝ)) x - 0)) = U.indicator 1 := by
      ext x; by_cases hx : x ∈ U <;> simp [hx]
    simp only [e, lintegral_indicator_one hU.measurableSet] at this
    exact this
  tfae_have 1 → 5 := by
    intro h A _ hA
    have h' : Tendsto μs atTop (𝓝 μ) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr (key1.mp h)
    exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h' hA
  tfae_have 5 → 4 := by
    intro h U hU
    exact le_liminf_measure_open_of_forall_tendsto_measure
      (μ := (μ : Measure E)) (μs := fun d => (μs d : Measure E)) (fun hE hb => h _ hE hb) U hU
  tfae_finish
