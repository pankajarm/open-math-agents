import OMAStatements.S_mo_449468_c2
import Mathlib

namespace W12h
open OMA.S_mo_449468_c2 MeasureTheory Filter Topology Set

lemma grad {n : ℕ} {E : ℝ} (p : V n) (hp : kin p = E) : ‖gradient kin p‖ = √(2 * E) := by
  have h : HasGradientAt (kin (n := n)) p p := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := ((hasStrictFDerivAt_norm_sq p).hasFDerivAt).const_mul (1/2 : ℝ)
    have e : (fun p : V n => 1 / 2 * ‖p‖ ^ 2) = kin := by funext p; simp only [kin]; ring
    have e2 : (1/2 : ℝ) • (2 • (innerSL ℝ) p) = (InnerProductSpace.toDual ℝ (V n)) p := by
      ext v; simp
    rw [e, e2] at h1
    exact h1
  rw [h.gradient, ← hp]
  unfold kin
  rw [show 2 * (‖p‖ ^ 2 / 2) = ‖p‖ ^ 2 by ring, Real.sqrt_sq (norm_nonneg _)]

/-- integration in polar coordinates -/
lemma polar {n : ℕ} (hn : 1 ≤ n) (g : V n → ℝ) (hg : Integrable g) :
    ∫ x, g x = ∫ r in Ioi (0:ℝ), r ^ (n - 1) *
      ∫ ω : Metric.sphere (0 : V n) 1, g (r • (ω : V n)) ∂(volume : Measure (V n)).toSphere := by
  have hdim : Module.finrank ℝ (V n) = n := by simp
  have : Nontrivial (V n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hdim]; omega)
  set σ := (volume : Measure (V n)).toSphere
  let g' : Metric.sphere (0 : V n) 1 × Ioi (0:ℝ) → ℝ := fun z => g ((z.2 : ℝ) • (z.1 : V n))
  have hmp := (volume : Measure (V n)).measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at hmp
  have hme := (Homeomorph.measurableEmbedding (homeomorphUnitSphereProd (V n)))
  have hcomp : ∀ x : ({(0 : V n)}ᶜ : Set (V n)), g' (homeomorphUnitSphereProd (V n) x) = g x := by
    intro x
    have hx : ‖(x : V n)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp only [g', homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
  have hint : Integrable g' (σ.prod (Measure.volumeIoiPow (n - 1))) := by
    rw [← hmp.integrable_comp_emb hme]
    have : g' ∘ (homeomorphUnitSphereProd (V n)) = g ∘ Subtype.val := funext hcomp
    rw [this, ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hg.integrableOn
  calc ∫ x, g x = ∫ x : ({(0 : V n)}ᶜ : Set (V n)), g x ∂((volume : Measure (V n)).comap (Subtype.val : ({(0 : V n)}ᶜ : Set (V n)) → V n)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl g, restrict_compl_singleton]
    _ = ∫ z, g' z ∂(σ.prod (Measure.volumeIoiPow (n - 1))) := by
        rw [← hmp.integral_comp hme]
        exact integral_congr_ae (Eventually.of_forall fun x => (hcomp x).symm)
    _ = ∫ r : Ioi (0:ℝ), (∫ ω, g ((r : ℝ) • (ω : V n)) ∂σ) ∂(Measure.volumeIoiPow (n - 1)) :=
        integral_prod_symm g' hint
    _ = _ := by
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul,
        integral_subtype_comap measurableSet_Ioi fun a : ℝ => Real.toNNReal (a ^ (n - 1)) • ∫ ω, g (a • (ω : V n)) ∂σ]
      · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), smul_eq_mul]
      · exact (measurable_subtype_coe.pow_const _).real_toNNReal

lemma kin_cont {n : ℕ} : Continuous (kin (n := n)) := by unfold kin; fun_prop

lemma pshell_compact {n : ℕ} (a b : ℝ) : IsCompact {p : V n | a ≤ kin p ∧ kin p ≤ b} := by
  refine (isCompact_closedBall (0 : V n) (√(2 * b))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const kin_cont).inter (isClosed_le kin_cont continuous_const)
  · intro p hp
    rw [mem_closedBall_zero_iff]
    apply Real.le_sqrt_of_sq_le
    have := hp.2
    unfold kin at this; linarith

lemma shell_eq {n : ℕ} (K : Set (V n)) (E δ : ℝ) :
    shell K E δ = K ×ˢ {p : V n | E ≤ kin p ∧ kin p ≤ E + δ} := rfl

/-- position average -/
noncomputable def av {n : ℕ} (K : Set (V n)) (f : V n × V n → ℝ) (p : V n) : ℝ := ∫ q in K, f (q, p)

lemma av_cont {n : ℕ} {K : Set (V n)} (hK : IsCompact K) {f : V n × V n → ℝ} (hf : Continuous f) :
    Continuous (av K f) := by
  unfold av
  apply continuous_parametric_integral_of_continuous _ hK
  exact hf.comp (continuous_snd.prodMk continuous_fst)

/-- radial density -/
noncomputable def rad {n : ℕ} (K : Set (V n)) (f : V n × V n → ℝ) (r : ℝ) : ℝ :=
  r ^ (n - 1) * ∫ ω : Metric.sphere (0 : V n) 1, av K f (r • (ω : V n)) ∂(volume : Measure (V n)).toSphere

lemma rad_cont {n : ℕ} {K : Set (V n)} (hK : IsCompact K) {f : V n × V n → ℝ} (hf : Continuous f) :
    Continuous (rad K f) := by
  unfold rad
  refine (continuous_pow _).mul ?_
  have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure (V n)).toSphere)
    (s := (univ : Set (Metric.sphere (0 : V n) 1)))
    (f := fun (r : ℝ) (ω : Metric.sphere (0 : V n) 1) => av K f (r • (ω : V n)))
    ((av_cont hK hf).comp (by fun_prop)) isCompact_univ
  simpa using h

lemma rad_surf {n : ℕ} {K : Set (V n)} (hK : IsCompact K) {f : V n × V n → ℝ} (hf : Continuous f) (E : ℝ) :
    rad K f √(2 * E) = surf K E f := by
  unfold rad surf av
  congr 1
  have h2 : Integrable (Function.uncurry fun (ω : Metric.sphere (0 : V n) 1) (q : V n) => f (q, √(2 * E) • (ω : V n)))
      ((volume : Measure (V n)).toSphere.prod (volume.restrict K)) := by
    have h3 : IntegrableOn (Function.uncurry fun (ω : Metric.sphere (0 : V n) 1) (q : V n) => f (q, √(2 * E) • (ω : V n)))
        (univ ×ˢ K) ((volume : Measure (V n)).toSphere.prod volume) := by
      apply ContinuousOn.integrableOn_compact (isCompact_univ.prod hK)
      apply Continuous.continuousOn
      simp only [Function.uncurry_def]
      fun_prop
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h3
  exact integral_integral_swap h2

lemma shell_int {n : ℕ} (hn : 1 ≤ n) {K : Set (V n)} (hK : IsCompact K) {f : V n × V n → ℝ} (hf : Continuous f)
    {E δ : ℝ} (hE : 0 < E) (hδ : 0 < δ) :
    ∫ z in shell K E δ, f z = ∫ r in √(2 * E)..√(2 * (E + δ)), rad K f r := by
  have hPc := pshell_compact (n := n) E (E + δ)
  have hPm := hPc.measurableSet
  have hab : √(2 * E) ≤ √(2 * (E + δ)) := Real.sqrt_le_sqrt (by linarith)
  have ha : 0 < √(2 * E) := Real.sqrt_pos.2 (by linarith)
  have h1 : IntegrableOn f (K ×ˢ {p : V n | E ≤ kin p ∧ kin p ≤ E + δ}) (volume.prod volume) :=
    hf.continuousOn.integrableOn_compact (hK.prod hPc)
  have h1' : Integrable f ((volume.restrict K).prod (volume.restrict {p : V n | E ≤ kin p ∧ kin p ≤ E + δ})) := by
    rwa [IntegrableOn, ← Measure.prod_restrict] at h1
  have h2 : ∫ z in shell K E δ, f z = ∫ p in {p : V n | E ≤ kin p ∧ kin p ≤ E + δ}, av K f p := by
    rw [shell_eq, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm f h1']
    rfl
  rw [h2, ← integral_indicator hPm, polar hn _
    ((integrable_indicator_iff hPm).2 ((av_cont hK hf).continuousOn.integrableOn_compact hPc)),
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  have hsub : Icc √(2 * E) √(2 * (E + δ)) ⊆ Ioi 0 := fun r hr => lt_of_lt_of_le ha hr.1
  rw [← inter_eq_self_of_subset_right hsub, ← setIntegral_indicator measurableSet_Icc]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : 0 < r := hr
  have hmem : ∀ ω : Metric.sphere (0 : V n) 1, (r • (ω : V n) ∈ {p : V n | E ≤ kin p ∧ kin p ≤ E + δ}) ↔
      r ∈ Icc √(2 * E) √(2 * (E + δ)) := by
    intro ω
    have hω : ‖(ω : V n)‖ = 1 := by simp
    have hk : kin (r • (ω : V n)) = r ^ 2 / 2 := by
      unfold kin; rw [norm_smul, hω, Real.norm_of_nonneg hr.le, mul_one]
    change (E ≤ kin _ ∧ kin _ ≤ E + δ) ↔ _
    rw [hk, mem_Icc, Real.sqrt_le_left hr.le, Real.le_sqrt' hr]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  by_cases h : r ∈ Icc √(2 * E) √(2 * (E + δ))
  · rw [indicator_of_mem h]
    unfold rad
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun ω => indicator_of_mem ((hmem ω).2 h) _)
  · rw [indicator_of_notMem h]
    have : (fun ω : Metric.sphere (0 : V n) 1 =>
        ({p : V n | E ≤ kin p ∧ kin p ≤ E + δ}).indicator (av K f) (r • (ω : V n))) = fun _ => 0 :=
      funext fun ω => indicator_of_notMem (fun h' => h ((hmem ω).1 h')) _
    rw [this]; simp

lemma lim {n : ℕ} (hn : 1 ≤ n) {K : Set (V n)} (hK : IsCompact K) {f : V n × V n → ℝ} (hf : Continuous f)
    {E : ℝ} (hE : 0 < E) :
    Tendsto (fun δ : ℝ => (1 / δ) * ∫ z in shell K E δ, f z) (𝓝[>] 0) (𝓝 (surf K E f / √(2 * E))) := by
  have hc := rad_cont hK hf
  have hs : HasDerivAt (fun δ : ℝ => √(2 * (E + δ))) (1 / √(2 * E)) 0 := by
    have h1 : HasDerivAt (fun δ : ℝ => 2 * (E + δ)) 2 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_add E).const_mul 2
    have h2 := h1.sqrt (by simp; linarith)
    convert h2 using 1
    rw [add_zero]; field_simp
  have hI : HasDerivAt (fun x : ℝ => ∫ r in √(2 * E)..x, rad K f r) (rad K f √(2 * E)) √(2 * (E + 0)) := by
    rw [add_zero]
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hD := (hI.comp (0:ℝ) hs).tendsto_slope_zero_right
  rw [rad_surf hK hf, mul_one_div] at hD
  refine hD.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [shell_int hn hK hf hE hδ]
  simp

lemma surf_one {n : ℕ} (hn : 1 ≤ n) {K : Set (V n)} (hK : IsCompact K) (hK0 : 0 < volume K) {E : ℝ} (hE : 0 < E) :
    0 < surf K E (fun _ => 1) := by
  have hdim : Module.finrank ℝ (V n) = n := by simp
  have : Nontrivial (V n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hdim]; omega)
  have h1 : 0 < volume.real K := ENNReal.toReal_pos hK0.ne' hK.measure_lt_top.ne
  have h2 : 0 < (volume : Measure (V n)).toSphere.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 (volume : Measure (V n)).toSphere_ne_zero) (measure_ne_top _ _)
  have h3 : 0 < √(2 * E) := Real.sqrt_pos.2 (by linarith)
  unfold surf
  simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one]
  positivity

end W12h

open OMA.S_mo_449468_c2 W12h MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_449468_c2.main := by
  intro n hn K hK E hE
  refine ⟨fun p hp => grad p hp, fun f hf => ⟨lim hn hK hf hE, fun hK0 => ?_⟩⟩
  have h1 := surf_one hn hK hK0 hE
  have h3 : 0 < √(2 * E) := Real.sqrt_pos.2 (by linarith)
  refine ⟨h1, ?_⟩
  have h2 := (lim hn hK hf hE).div (lim hn hK (f := fun _ => (1:ℝ)) continuous_const hE) (by positivity)
  rw [div_div_div_cancel_right₀ h3.ne'] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ : (0:ℝ) < δ := hδ
  simp only [Pi.div_apply]
  rw [mul_div_mul_left _ _ (by positivity : (1 / δ) ≠ 0)]
  simp [Measure.real]
