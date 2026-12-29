import OMAStatements.S_mo_234787_c2
import Mathlib

namespace OMA.P_mo_234787_c2
open OMA.S_mo_234787_c2
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology BoundedContinuousFunction

section general

variable {Ω : Type*}

lemma hist_mono (B : ℝ≥0 → Ω → ℝ) {s t : ℝ≥0} (h : s ≤ t) : hist B s ≤ hist B t :=
  biSup_mono fun _ hr => le_trans hr h

lemma hist_le [m : MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) (t : ℝ≥0) :
    hist B t ≤ m := iSup₂_le fun s _ => (hm s).comap_le

lemma meas_hist (B : ℝ≥0 → Ω → ℝ) {s t : ℝ≥0} (h : s ≤ t) : Measurable[hist B t] (B s) := by
  have h1 : MeasurableSpace.comap (B s) inferInstance ≤ hist B t :=
    le_iSup₂ (f := fun s (_ : s ≤ t) => MeasurableSpace.comap (B s) inferInstance) s h
  exact (comap_measurable (B s)).mono h1 le_rfl

/-- A map into the path space is measurable when its coordinates are. -/
lemma path_meas {T : ℝ≥0} {m : MeasurableSpace Ω} (p : Ω → C(Set.Icc (0 : ℝ≥0) T, ℝ))
    (hp : ∀ s, Measurable fun ω => p ω s) : @Measurable Ω _ m (borel _) p := by
  let _ : MeasurableSpace C(Set.Icc (0 : ℝ≥0) T, ℝ) := borel _
  have : BorelSpace C(Set.Icc (0 : ℝ≥0) T, ℝ) := ⟨rfl⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ≥0) T)
  have hdist : ∀ w : C(Set.Icc (0 : ℝ≥0) T, ℝ), Measurable fun ω => dist (p ω) w := by
    intro w
    refine measurable_of_Iic fun r => ?_
    by_cases hr : 0 ≤ r
    · have e : (fun ω => dist (p ω) w) ⁻¹' Set.Iic r = ⋂ d ∈ D, {ω | |p ω d - w d| ≤ r} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_ofPred_eq]
        rw [ContinuousMap.dist_le hr]
        constructor
        · intro h d _; exact h d
        · intro h s
          have hcl : IsClosed {s : Set.Icc (0 : ℝ≥0) T | dist (p ω s) (w s) ≤ r} :=
            isClosed_le (by fun_prop) continuous_const
          have : closure D ⊆ {s : Set.Icc (0 : ℝ≥0) T | dist (p ω s) (w s) ≤ r} :=
            hcl.closure_subset_iff.2 fun d hd => h d hd
          exact this (hDd s)
      rw [e]
      refine MeasurableSet.biInter hDc fun d _ => ?_
      exact measurableSet_le ((hp d).sub_const _).norm measurable_const
    · have e : (fun ω => dist (p ω) w) ⁻¹' Set.Iic r = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le (not_le.1 hr) dist_nonneg
      rw [e]; exact MeasurableSet.empty
  refine measurable_of_isOpen fun O hO => ?_
  -- countable dense sequence of centres
  have hbasis := TopologicalSpace.exists_countable_dense C(Set.Icc (0 : ℝ≥0) T, ℝ)
  obtain ⟨E, hEc, hEd⟩ := hbasis
  have e : p ⁻¹' O = ⋃ w ∈ E, ⋃ q : ℚ, ⋃ (_ : Metric.ball w (q : ℝ) ⊆ O), {ω | dist (p ω) w < q} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro h
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO _ h
      obtain ⟨w, hwE, hw⟩ := Metric.dense_iff.1 hEd (p ω) (ε / 3) (by positivity)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show ε / 3 < ε / 2 by linarith)
      refine ⟨w, hw, q, ?_, ?_⟩
      · intro z hz
        apply hball
        rw [Metric.mem_ball] at hz hwE ⊢
        calc dist z (p ω) ≤ dist z w + dist w (p ω) := dist_triangle _ _ _
          _ < ε := by linarith
      · rw [Metric.mem_ball] at hwE
        rw [dist_comm]; linarith
    · rintro ⟨w, _, q, hsub, hd⟩
      exact hsub hd
  rw [e]
  refine MeasurableSet.biUnion hEc fun w _ => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_lt (hdist w) measurable_const

/-- `f` agrees almost surely with a function measurable for the smaller σ-algebra. -/
def AM {β : Type*} [MeasurableSpace β] (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → β) : Prop := ∃ g : Ω → β, Measurable[m] g ∧ f =ᵐ[P] g

lemma limsup_meas [MeasurableSpace Ω] {f : ℕ → Ω → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable fun ω => limsup (fun n => f n ω) atTop := Measurable.limsup hf

lemma inf_meas [MeasurableSpace Ω] (A : ℝ≥0 → Set Ω) (hA : ∀ r, MeasurableSet (A r)) [∀ r ω, Decidable (ω ∈ A r)] :
    Measurable fun ω => ⨅ q : ℚ≥0, if ω ∈ A q then ((q : ℝ≥0) : ENNReal) else ⊤ :=
  Measurable.iInf fun q => Measurable.ite (hA q) measurable_const measurable_const

lemma AM.lim {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, AM m P (f n)) (h : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) : AM m P g := by
  choose f' hf' he using hf
  refine ⟨fun ω => limsup (fun n => f' n ω) atTop, @limsup_meas _ m _ hf', ?_⟩
  filter_upwards [h, ae_all_iff.2 he] with ω h1 h2
  have : (fun n => f n ω) = fun n => f' n ω := funext h2
  rw [this] at h1
  exact h1.limsup_eq.symm

lemma iInf_rat (x : ℝ≥0) : (⨅ q : ℚ≥0, if x ≤ (q : ℝ≥0) then ((q : ℝ≥0) : ENNReal) else ⊤) = x := by
  apply le_antisymm
  · refine le_of_forall_gt fun y hy => ?_
    obtain ⟨z, hz1, hz2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hy
    have hz1' : x < z := by exact_mod_cast hz1
    obtain ⟨q, hq0, hq1, hq2⟩ := (NNReal.lt_iff_exists_rat_btwn x z).1 hz1'
    let q' : ℚ≥0 := ⟨q, hq0⟩
    have e : ((q' : ℚ≥0) : ℝ≥0) = Real.toNNReal q := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (by exact_mod_cast hq0)]
      rfl
    refine lt_of_le_of_lt (iInf_le (fun q : ℚ≥0 => if x ≤ (q : ℝ≥0) then ((q : ℝ≥0) : ENNReal) else ⊤) q') ?_
    show (if x ≤ ((q' : ℚ≥0) : ℝ≥0) then (((q' : ℚ≥0) : ℝ≥0) : ENNReal) else ⊤) < y
    rw [e, if_pos hq1.le]
    exact lt_trans (by exact_mod_cast hq2) hz2
  · refine le_iInf fun q => ?_
    split_ifs with h
    · exact_mod_cast h
    · exact le_top

/-- A random time whose events are known up to null sets is known up to a null set. -/
lemma time_AM {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} (τ : Ω → ℝ≥0)
    (h : ∀ r : ℝ≥0, ∃ A', MeasurableSet[m] A' ∧ {ω | τ ω ≤ r} =ᵐ[P] A') : AM m P τ := by
  classical
  choose A hA he using h
  let Ψ : Ω → ENNReal := fun ω => ⨅ q : ℚ≥0, if ω ∈ A q then ((q : ℝ≥0) : ENNReal) else ⊤
  have hΨ : Measurable[m] Ψ := @inf_meas _ m A hA _
  refine ⟨fun ω => (Ψ ω).toNNReal, ENNReal.measurable_toNNReal.comp hΨ, ?_⟩
  have h1 : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, (ω ∈ {ω | τ ω ≤ (q : ℝ≥0)}) = (ω ∈ A q) := ae_all_iff.2 fun q => he q
  filter_upwards [h1] with ω h1
  have : Ψ ω = τ ω := by
    rw [← iInf_rat (τ ω)]
    refine iInf_congr fun q => ?_
    have h2 : (τ ω ≤ (q : ℝ≥0)) = (ω ∈ A q) := h1 q
    simp only [h2]
  rw [this, ENNReal.toNNReal_coe]

lemma AM.event {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} (A : Set Ω)
    (h : AM m P (A.indicator fun _ => (1 : ℝ))) : ∃ A', MeasurableSet[m] A' ∧ A =ᵐ[P] A' := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨g ⁻¹' Set.Ioi (1 / 2), hg measurableSet_Ioi, ?_⟩
  filter_upwards [he] with ω h1
  show (ω ∈ A) = (ω ∈ g ⁻¹' Set.Ioi (1 / 2))
  rw [Set.mem_preimage, ← h1]
  by_cases h2 : ω ∈ A
  · simp only [h2, Set.indicator_of_mem, Set.mem_Ioi, eq_iff_iff, true_iff]; norm_num
  · simp only [h2, Set.indicator_of_notMem, not_false_eq_true, Set.mem_Ioi, eq_iff_iff, false_iff]; norm_num

/-- The ramp that is `1` up to `t` and `0` from `s` on. -/
noncomputable def ramp (t s : ℝ≥0) : ℝ≥0 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => max 0 (min 1 (((s : ℝ) - x) / ((s : ℝ) - t)))) (by fun_prop) 1 (by
      intro x
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · exact le_trans (by norm_num) (le_max_left _ _)
      · exact max_le zero_le_one (min_le_left _ _))

lemma ramp_one {t s x : ℝ≥0} (hts : t < s) (hx : x ≤ t) : ramp t s x = 1 := by
  have h1 : (t : ℝ) < s := by exact_mod_cast hts
  have h2 : (x : ℝ) ≤ t := by exact_mod_cast hx
  show max 0 (min 1 (((s : ℝ) - x) / ((s : ℝ) - t))) = 1
  rw [min_eq_left, max_eq_right zero_le_one]
  rw [le_div_iff₀ (by linarith)]; linarith

lemma ramp_zero {t s x : ℝ≥0} (hts : t < s) (hx : s ≤ x) : ramp t s x = 0 := by
  have h1 : (t : ℝ) < s := by exact_mod_cast hts
  have h2 : (s : ℝ) ≤ x := by exact_mod_cast hx
  show max 0 (min 1 (((s : ℝ) - x) / ((s : ℝ) - t))) = 0
  rw [max_eq_left]
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma ramp_min {t s : ℝ≥0} (hts : t < s) (x : ℝ≥0) : ramp t s (min x s) = ramp t s x := by
  rcases le_total x s with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, ramp_zero hts le_rfl, ramp_zero hts h]

variable [mΩ : MeasurableSpace Ω]

omit mΩ in
lemma path_hist (B : ℝ≥0 → Ω → ℝ) (hB : ∀ ω, Continuous fun t => B t ω) (T : ℝ≥0) :
    hist B T ≤ @MeasurableSpace.comap _ _ (path B hB T) (borel _) := by
  let _ : MeasurableSpace C(Set.Icc (0 : ℝ≥0) T, ℝ) := borel _
  have _ : BorelSpace C(Set.Icc (0 : ℝ≥0) T, ℝ) := ⟨rfl⟩
  refine iSup₂_le fun s hs => ?_
  have h1 : Measurable fun w : C(Set.Icc (0 : ℝ≥0) T, ℝ) => w ⟨s, zero_le, hs⟩ :=
    (by fun_prop : Continuous fun w : C(Set.Icc (0 : ℝ≥0) T, ℝ) => w ⟨s, zero_le, hs⟩).measurable
  have h2 : B s = (fun w : C(Set.Icc (0 : ℝ≥0) T, ℝ) => w ⟨s, zero_le, hs⟩) ∘ path B hB T := rfl
  rw [h2, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono h1.comap_le

/-- Functions of the times converge in `L¹` when the limit is determined by the path. -/
lemma conv_L1 (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : ∀ ω, Continuous fun t => B t ω) (T : ℝ≥0) (τn : ℕ → Ω → ℝ≥0) (τ : Ω → ℝ≥0)
    (hm : ∀ t, Measurable (B t)) (hτn : ∀ n, Measurable (τn n)) (hτ : Measurable τ)
    (hd : ∀ t, InHist P B T {ω | τ ω ≤ t}) (hc : ConvLaw P B hB T τn τ) (g : ℝ≥0 →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, ‖g (τn n ω) - g (τ ω)‖ ∂P) atTop (𝓝 0) := by
  let _ : MeasurableSpace C(Set.Icc (0 : ℝ≥0) T, ℝ) := borel _
  have _ : BorelSpace C(Set.Icc (0 : ℝ≥0) T, ℝ) := ⟨rfl⟩
  have hpm : Measurable (path B hB T) := path_meas _ fun s => hm s
  obtain ⟨τ', hτ', he⟩ := time_AM (P := P) (m := hist B T) τ hd
  have hτ'' : Measurable[MeasurableSpace.comap (path B hB T) inferInstance] τ' :=
    hτ'.mono (path_hist B hB T) le_rfl
  obtain ⟨θ, hθ, hθe⟩ := hτ''.exists_eq_measurable_comp
  have hgθ : Measurable fun w => g (θ w) := g.continuous.measurable.comp hθ
  have : IsProbabilityMeasure (P.map (path B hB T)) := Measure.isProbabilityMeasure_map hpm.aemeasurable
  have hint : Integrable (fun w => g (θ w)) (P.map (path B hB T)) :=
    Integrable.of_bound hgθ.aestronglyMeasurable ‖g‖ (Eventually.of_forall fun w => g.norm_coe_le_norm _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F0, hF0, _⟩ := hint.exists_boundedContinuous_integral_sub_le (show 0 < ε / 4 by positivity)
  let h : (C(Set.Icc (0 : ℝ≥0) T, ℝ) × ℝ≥0) →ᵇ ℝ :=
    g.compContinuous ⟨Prod.snd, continuous_snd⟩ - F0.compContinuous ⟨Prod.fst, continuous_fst⟩
  have hG := hc h.normComp
  have e1 : ∀ (σ : Ω → ℝ≥0) ω, h.normComp (path B hB T ω, σ ω) = ‖g (σ ω) - F0 (path B hB T ω)‖ := fun _ _ => rfl
  simp only [e1] at hG
  have hlim : ∫ ω, ‖g (τ ω) - F0 (path B hB T ω)‖ ∂P ≤ ε / 4 := by
    rw [integral_map hpm.aemeasurable (by
      exact (hgθ.sub F0.continuous.measurable).norm.aestronglyMeasurable)] at hF0
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hF0
    filter_upwards [he] with ω h1
    rw [h1, hθe]; rfl
  have hI : ∀ σ : Ω → ℝ≥0, Measurable σ → Integrable (fun ω => ‖g (σ ω) - F0 (path B hB T ω)‖) P := by
    intro σ hσ
    refine Integrable.of_bound (C := ‖g‖ + ‖F0‖) ((g.continuous.measurable.comp hσ).sub
      (F0.continuous.measurable.comp hpm)).norm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (g.norm_coe_le_norm _) (F0.norm_coe_le_norm _))
  have hev := hG.eventually_lt_const (show _ < ε / 2 by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn => ?_⟩
  have h0 : 0 ≤ ∫ ω, ‖g (τn n ω) - g (τ ω)‖ ∂P := integral_nonneg fun _ => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  calc ∫ ω, ‖g (τn n ω) - g (τ ω)‖ ∂P
      ≤ ∫ ω, (‖g (τn n ω) - F0 (path B hB T ω)‖ + ‖g (τ ω) - F0 (path B hB T ω)‖) ∂P := by
        refine integral_mono ?_ ((hI _ (hτn n)).add (hI _ hτ)) fun ω => ?_
        · refine Integrable.of_bound (C := ‖g‖ + ‖g‖) ((g.continuous.measurable.comp (hτn n)).sub
            (g.continuous.measurable.comp hτ)).norm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
          rw [norm_norm]
          exact (norm_sub_le _ _).trans (add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _))
        · have := norm_sub_le (g (τn n ω) - F0 (path B hB T ω)) (g (τ ω) - F0 (path B hB T ω))
          rwa [sub_sub_sub_cancel_right] at this
    _ = ∫ ω, ‖g (τn n ω) - F0 (path B hB T ω)‖ ∂P + ∫ ω, ‖g (τ ω) - F0 (path B hB T ω)‖ ∂P :=
        integral_add (hI _ (hτn n)) (hI _ hτ)
    _ < ε := by have := hN n hn; linarith

lemma ramp_AM (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : ∀ ω, Continuous fun t => B t ω) (T : ℝ≥0) (τn : ℕ → Ω → ℝ≥0) (τ : Ω → ℝ≥0)
    (hm : ∀ t, Measurable (B t)) (hτn : ∀ n, Measurable (τn n)) (hτ : Measurable τ)
    (hs : ∀ n, IsStopAE P B T (τn n)) (hd : ∀ t, InHist P B T {ω | τ ω ≤ t})
    (hc : ConvLaw P B hB T τn τ) (t s : ℝ≥0) (hts : t < s) (hsT : s ≤ T) :
    AM (hist B s) P fun ω => ramp t s (τ ω) := by
  have hcv := conv_L1 P B hB T τn τ hm hτn hτ hd hc (ramp t s)
  have hmg : ∀ σ : Ω → ℝ≥0, Measurable σ → AEStronglyMeasurable (fun ω => ramp t s (σ ω)) P := fun σ hσ =>
    ((ramp t s).continuous.measurable.comp hσ).aestronglyMeasurable
  have hbd : ∀ n, Integrable (fun ω => ramp t s (τn n ω) - ramp t s (τ ω)) P := fun n =>
    Integrable.of_bound (C := ‖ramp t s‖ + ‖ramp t s‖) ((hmg _ (hτn n)).sub (hmg _ hτ))
      (Eventually.of_forall fun ω => (norm_sub_le _ _).trans
        (add_le_add ((ramp t s).norm_coe_le_norm _) ((ramp t s).norm_coe_le_norm _)))
  have hme : TendstoInMeasure P (fun n ω => ramp t s (τn n ω)) atTop fun ω => ramp t s (τ ω) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (fun n => hmg _ (hτn n)) (hmg _ hτ) ?_
    have : ∀ n, eLpNorm ((fun ω => ramp t s (τn n ω)) - fun ω => ramp t s (τ ω)) 1 P =
        ENNReal.ofReal (∫ ω, ‖ramp t s (τn n ω) - ramp t s (τ ω)‖ ∂P) := by
      intro n
      rw [eLpNorm_one_eq_lintegral_enorm]
      exact (ofReal_integral_norm_eq_lintegral_enorm (hbd n)).symm
    simp only [this]
    have h1 := ENNReal.tendsto_ofReal hcv
    rwa [ENNReal.ofReal_zero] at h1
  obtain ⟨ns, _, hns⟩ := hme.exists_seq_tendsto_ae
  refine AM.lim (f := fun i ω => ramp t s (τn (ns i) ω)) (fun i => ?_) hns
  have h1 : AM (hist B s) P fun ω => min (τn (ns i) ω) s := by
    refine time_AM _ fun r => ?_
    rcases le_or_gt s r with hr | hr
    · refine ⟨Set.univ, @MeasurableSet.univ _ (hist B s), ?_⟩
      have : {ω | min (τn (ns i) ω) s ≤ r} = Set.univ := by
        ext ω; simp [hr]
      rw [this]
      exact EventuallyEq.rfl
    · obtain ⟨A', hA', he⟩ := hs (ns i) r (hr.le.trans hsT)
      refine ⟨A', hist_mono B hr.le _ hA', ?_⟩
      have : {ω | min (τn (ns i) ω) s ≤ r} = {ω | τn (ns i) ω ≤ r} := by
        ext ω; simp [not_le.2 hr]
      rw [this]; exact he
  obtain ⟨f, hf, he⟩ := h1
  refine ⟨fun ω => ramp t s (f ω), (ramp t s).continuous.measurable.comp hf, ?_⟩
  filter_upwards [he] with ω h2
  rw [← h2, ramp_min hts]

lemma small (c : ℝ≥0) : Tendsto (fun k : ℕ => c / ((k : ℝ≥0) + 1)) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]
  have := (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)).comp (tendsto_add_atTop_nat 1)
  refine this.congr fun k => ?_
  simp

theorem part_two (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : ∀ ω, Continuous fun t => B t ω) (T : ℝ≥0) (τn : ℕ → Ω → ℝ≥0) (τ : Ω → ℝ≥0)
    (hm : ∀ t, Measurable (B t)) (hτn : ∀ n, Measurable (τn n)) (hτ : Measurable τ)
    (hs : ∀ n, IsStopAE P B T (τn n)) (hd : ∀ t, InHist P B T {ω | τ ω ≤ t})
    (hc : ConvLaw P B hB T τn τ) (t s : ℝ≥0) (hts : t < s) (hsT : s ≤ T) :
    InHist P B s {ω | τ ω ≤ t} := by
  have hd0 : 0 < s - t := tsub_pos_of_lt hts
  let r : ℕ → ℝ≥0 := fun k => t + (s - t) / ((k : ℝ≥0) + 1)
  have hr1 : ∀ k, t < r k := fun k => lt_add_of_pos_right _ (by positivity)
  have hr2 : ∀ k, r k ≤ s := by
    intro k
    have h1 : (s - t) / ((k : ℝ≥0) + 1) ≤ s - t := div_le_self zero_le (by simp)
    calc r k ≤ t + (s - t) := add_le_add_right h1 _
      _ = s := add_tsub_cancel_of_le hts.le
  have hr3 : Tendsto r atTop (𝓝 t) := by
    simpa using (small (s - t)).const_add t
  apply AM.event
  refine AM.lim (f := fun k ω => ramp t (r k) (τ ω)) (fun k => ?_) (Eventually.of_forall fun ω => ?_)
  · obtain ⟨f, hf, he⟩ := ramp_AM P B hB T τn τ hm hτn hτ hs hd hc t (r k) (hr1 k) ((hr2 k).trans hsT)
    exact ⟨f, hf.mono (hist_mono B (hr2 k)) le_rfl, he⟩
  · by_cases h : τ ω ≤ t
    · rw [Set.indicator_of_mem (show ω ∈ {ω | τ ω ≤ t} from h)]
      exact tendsto_const_nhds.congr fun k => (ramp_one (hr1 k) h).symm
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | τ ω ≤ t} from h)]
      have h2 := hr3.eventually_lt_const (not_le.1 h)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h2] with k hk
      exact (ramp_zero (hr1 k) hk.le).symm

end general

section brownian

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

omit mΩ in
lemma add_meas [MeasurableSpace Ω] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => f ω + g ω := hf.add hg

/-- The increments after time `t`. -/
def shiftB (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0 → ℝ := fun u => B (t + u) ω - B t ω

lemma indep_shift {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hBM : IsPreBrownianReal B P) (t : ℝ≥0) :
    Indep (hist B t) (MeasurableSpace.comap (shiftB B t) inferInstance) P := by
  have h1 := (IndepFun_iff_Indep _ _ _).1 (hBM.indepFun_shift t)
  refine indep_of_indep_of_le_left h1.symm ?_
  refine iSup₂_le fun s hs => ?_
  have h2 : B s = (fun f : Set.Iic t → ℝ => f ⟨s, hs⟩) ∘ fun ω (u : Set.Iic t) => B u ω := rfl
  rw [h2, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

lemma int_of_prod {X : Type*} [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] (A : Set Ω)
    (S : Ω → X) (hS : Measurable S)
    (h : ∀ E, MeasurableSet E → P (A ∩ S ⁻¹' E) = P A * P (S ⁻¹' E)) (f : X → ℝ) (hf : Measurable f) :
    ∫ ω in A, f (S ω) ∂P = P.real A * ∫ ω, f (S ω) ∂P := by
  have h1 : (P.restrict A).map S = P A • P.map S := by
    ext E hE
    rw [Measure.map_apply hS hE, Measure.restrict_apply (hS hE), Set.inter_comm, h E hE,
      Measure.smul_apply, Measure.map_apply hS hE, smul_eq_mul]
  rw [← integral_map hS.aemeasurable hf.aestronglyMeasurable, h1, integral_smul_measure,
    integral_map hS.aemeasurable hf.aestronglyMeasurable]
  rfl

/-- An event known immediately after `t` is independent of finitely many increments after `t`. -/
lemma cyl {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hBM : IsPreBrownianReal B P)
    (hB : ∀ ω, Continuous fun t => B t ω) (hm : ∀ t, Measurable (B t)) {t T : ℝ≥0} (htT : t < T)
    (A : Set Ω) (h : ∀ s, t < s → s ≤ T → InHist P B s A) (D : Set Ω)
    (hD : MeasurableSet[hist B t] D) (J : Finset ℝ≥0) (E : Set (J → ℝ)) (hE : MeasurableSet E) :
    P (A ∩ D ∩ (fun ω (j : J) => shiftB B t ω j) ⁻¹' E) =
      P (A ∩ D) * P ((fun ω (j : J) => shiftB B t ω j) ⁻¹' E) := by
  let S : ℝ≥0 → Ω → J → ℝ := fun r ω j => shiftB B r ω j
  have hSm : ∀ r, Measurable (S r) := fun r => measurable_pi_iff.2 fun j => (hm _).sub (hm _)
  have hd0 : 0 < T - t := tsub_pos_of_lt htT
  let r : ℕ → ℝ≥0 := fun k => t + (T - t) / ((k : ℝ≥0) + 1)
  have hr1 : ∀ k, t < r k := fun k => lt_add_of_pos_right _ (by positivity)
  have hr2 : ∀ k, r k ≤ T := by
    intro k
    have h1 : (T - t) / ((k : ℝ≥0) + 1) ≤ T - t := div_le_self zero_le (by simp)
    calc r k ≤ t + (T - t) := add_le_add_right h1 _
      _ = T := add_tsub_cancel_of_le htT.le
  have hr3 : Tendsto r atTop (𝓝 t) := by simpa using (small (T - t)).const_add t
  have key : ∀ f : (J → ℝ) →ᵇ ℝ, ∫ ω in A ∩ D, f (S t ω) ∂P = P.real (A ∩ D) * ∫ ω, f (S t ω) ∂P := by
    intro f
    have hk : ∀ k, ∫ ω in A ∩ D, f (S (r k) ω) ∂P = P.real (A ∩ D) * ∫ ω, f (S (r k) ω) ∂P := by
      intro k
      refine int_of_prod _ _ (hSm _) (fun E hE => ?_) f f.continuous.measurable
      obtain ⟨A', hA', he⟩ := h (r k) (hr1 k) (hr2 k)
      have hAD : (A ∩ D : Set Ω) =ᵐ[P] (A' ∩ D : Set Ω) := he.inter EventuallyEq.rfl
      have hAD' : MeasurableSet[hist B (r k)] (A' ∩ D) :=
        @MeasurableSet.inter _ (hist B (r k)) _ _ hA' (hist_mono B (hr1 k).le _ hD)
      have hADE : (A ∩ D ∩ S (r k) ⁻¹' E : Set Ω) =ᵐ[P] (A' ∩ D ∩ S (r k) ⁻¹' E : Set Ω) :=
        hAD.inter EventuallyEq.rfl
      rw [measure_congr hADE, measure_congr hAD]
      refine (Indep_iff _ _ _).1 (indep_shift hBM (r k)) _ _ hAD' ?_
      exact ⟨(fun (y : ℝ≥0 → ℝ) (j : J) => y j) ⁻¹' E,
        (measurable_pi_iff.2 fun j => measurable_pi_apply _) hE, rfl⟩
    have hpt : ∀ ω, Tendsto (fun k => f (S (r k) ω)) atTop (𝓝 (f (S t ω))) := by
      intro ω
      have h1 : Continuous fun r => S r ω :=
        continuous_pi fun j => ((hB ω).comp (continuous_id.add continuous_const)).sub (hB ω)
      exact ((f.continuous.comp h1).tendsto t).comp hr3
    have hdom : ∀ μ : Measure Ω, IsFiniteMeasure μ →
        Tendsto (fun k => ∫ ω, f (S (r k) ω) ∂μ) atTop (𝓝 (∫ ω, f (S t ω) ∂μ)) := by
      intro μ _
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
        (fun k => (f.continuous.measurable.comp (hSm _)).aestronglyMeasurable) (integrable_const _)
        (fun k => Eventually.of_forall fun ω => f.norm_coe_le_norm _) (Eventually.of_forall hpt)
    have h1 := hdom (P.restrict (A ∩ D)) inferInstance
    have h2 := (hdom P inferInstance).const_mul (P.real (A ∩ D))
    exact tendsto_nhds_unique (h1.congr hk) h2
  have hν : (P.restrict (A ∩ D)).map (S t) = P (A ∩ D) • P.map (S t) := by
    have : IsFiniteMeasure (P (A ∩ D) • P.map (S t)) := Measure.smul_finite _ (measure_ne_top _ _)
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map (hSm t).aemeasurable f.continuous.aestronglyMeasurable, integral_smul_measure,
      integral_map (hSm t).aemeasurable f.continuous.aestronglyMeasurable, key f]
    rfl
  have h3 := congrArg (fun μ => μ E) hν
  simp only [Measure.smul_apply, smul_eq_mul] at h3
  rw [Measure.map_apply (hSm t) hE, Measure.restrict_apply (hSm t hE), Measure.map_apply (hSm t) hE,
    Set.inter_comm] at h3
  exact h3

/-- For Brownian motion the information immediately after `t` is the information at `t`. -/
lemma germ {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hBM : IsPreBrownianReal B P)
    (hB : ∀ ω, Continuous fun t => B t ω) (hm : ∀ t, Measurable (B t)) {t T : ℝ≥0} (htT : t < T)
    (A : Set Ω) (h : ∀ s, t < s → s ≤ T → InHist P B s A) : InHist P B t A := by
  classical
  obtain ⟨A0, hA0, hAA0⟩ := h T htT le_rfl
  have h0 : ∀ s, t < s → s ≤ T → InHist P B s A0 := fun s h1 h2 => by
    obtain ⟨A', hA', he⟩ := h s h1 h2
    exact ⟨A', hA', hAA0.symm.trans he⟩
  have hA0m : MeasurableSet A0 := hist_le B hm T _ hA0
  have hle := hist_le B hm t
  let Y : Ω → ℝ := P[A0.indicator (fun _ => (1 : ℝ)) | hist B t]
  have hYm : Measurable[hist B t] Y := stronglyMeasurable_condExp.measurable
  let Y' : Ω → ENNReal := fun ω => ENNReal.ofReal (Y ω)
  have hY'm : Measurable[hist B t] Y' := ENNReal.measurable_ofReal.comp hYm
  have hind : Integrable (A0.indicator (fun _ => (1 : ℝ))) P := (integrable_const _).indicator hA0m
  have hY0 : 0 ≤ᵐ[P] Y := condExp_nonneg (Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have hYD : ∀ D, MeasurableSet[hist B t] D → ∫⁻ ω in D, Y' ω ∂P = P (A0 ∩ D) := by
    intro D hD
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn (ae_restrict_of_ae hY0),
      setIntegral_condExp hle hind hD, integral_indicator hA0m, integral_const, smul_eq_mul, mul_one]
    rw [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter, measureReal_restrict_apply hA0m]
    exact ofReal_measureReal
  let S : (J : Finset ℝ≥0) → Ω → J → ℝ := fun J ω j => shiftB B t ω j
  have hSm : ∀ J, Measurable (S J) := fun r => measurable_pi_iff.2 fun j => (hm _).sub (hm _)
  let 𝒞 : Set (Set Ω) := {C | ∃ D, MeasurableSet[hist B t] D ∧ ∃ (J : Finset ℝ≥0) (E : Set (J → ℝ)),
    MeasurableSet E ∧ C = D ∩ S J ⁻¹' E}
  have hpi : IsPiSystem 𝒞 := by
    rintro _ ⟨D1, hD1, J1, E1, hE1, rfl⟩ _ ⟨D2, hD2, J2, E2, hE2, rfl⟩ _
    refine ⟨D1 ∩ D2, @MeasurableSet.inter _ (hist B t) _ _ hD1 hD2, J1 ∪ J2,
      (fun (y : ↥(J1 ∪ J2) → ℝ) (j : J1) => y ⟨j, Finset.mem_union_left _ j.2⟩) ⁻¹' E1 ∩
        (fun (y : ↥(J1 ∪ J2) → ℝ) (j : J2) => y ⟨j, Finset.mem_union_right _ j.2⟩) ⁻¹' E2,
      ((measurable_pi_iff.2 fun j => measurable_pi_apply _) hE1).inter
        ((measurable_pi_iff.2 fun j => measurable_pi_apply _) hE2), ?_⟩
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨a, c⟩, b, d⟩
    · rintro ⟨⟨a, c⟩, b, d⟩; exact ⟨⟨a, b⟩, c, d⟩
  have hCm : ∀ C ∈ 𝒞, MeasurableSet C := by
    rintro _ ⟨D, hD, J, E, hE, rfl⟩
    exact (hle _ hD).inter (hSm J hE)
  let 𝒢 : Unit → MeasurableSpace Ω := fun _ => MeasurableSpace.generateFrom 𝒞
  have h𝒢 : 𝒢 () ≤ mΩ := MeasurableSpace.generateFrom_le hCm
  have g1 : hist B t ≤ 𝒢 () := by
    intro D hD
    refine MeasurableSpace.measurableSet_generateFrom ⟨D, hD, ∅, Set.univ, MeasurableSet.univ, ?_⟩
    simp
  have g2 : ∀ u, Measurable[𝒢 ()] fun ω => shiftB B t ω u := by
    intro u E hE
    refine MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, @MeasurableSet.univ _ (hist B t), {u},
      (fun y => y ⟨u, Finset.mem_singleton_self u⟩) ⁻¹' E, measurable_pi_apply _ hE, ?_⟩
    rw [Set.univ_inter]; rfl
  have g3 : hist B T ≤ 𝒢 () := by
    refine iSup₂_le fun u _ => ?_
    rcases le_total u t with hu | hu
    · exact ((meas_hist B hu).mono g1 le_rfl).comap_le
    · have e : B u = fun ω => B t ω + shiftB B t ω (u - t) := by
        funext ω
        simp only [shiftB, add_tsub_cancel_of_le hu]; ring
      have : Measurable[𝒢 ()] (B u) := by
        rw [e]
        exact @add_meas _ (𝒢 ()) _ _ ((meas_hist B le_rfl).mono g1 le_rfl) (g2 _)
      exact this.comap_le
  -- the two measures agree on the information at time `T`
  have hρ : ∀ C, MeasurableSet[hist B T] C → P (A0 ∩ C) = ∫⁻ ω in C, Y' ω ∂P := by
    have hcyl : ∀ C ∈ 𝒞, (P.restrict A0) C = (P.withDensity Y') C := by
      rintro C hC
      have hCm' := hCm C hC
      obtain ⟨D, hD, J, E, hE, rfl⟩ := hC
      rw [Measure.restrict_apply hCm', withDensity_apply _ hCm', Set.inter_comm, ← Set.inter_assoc,
        cyl hBM hB hm htT A0 h0 D hD J E hE, ← hYD D hD, ← lintegral_indicator hCm', ← lintegral_indicator (hle _ hD)]
      have hE' : MeasurableSet[MeasurableSpace.comap (shiftB B t) inferInstance] (S J ⁻¹' E) :=
        ⟨(fun (y : ℝ≥0 → ℝ) (j : J) => y j) ⁻¹' E, (measurable_pi_iff.2 fun j => measurable_pi_apply _) hE, rfl⟩
      have hsm : Measurable (shiftB B t) := measurable_pi_iff.2 fun u => (hm _).sub (hm _)
      have h3 := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hle hsm.comap_le
        (indep_shift hBM t) (f := D.indicator Y') (g := (S J ⁻¹' E).indicator fun _ => 1)
        (hY'm.indicator hD) (measurable_const.indicator hE')
      have h4 : ∫⁻ ω, (S J ⁻¹' E).indicator (fun _ => (1 : ENNReal)) ω ∂P = P (S J ⁻¹' E) := by
        rw [lintegral_indicator (hSm J hE)]; simp
      rw [h4] at h3
      refine h3.symm.trans (lintegral_congr fun ω => ?_)
      by_cases h5 : ω ∈ D <;> by_cases h6 : ω ∈ S J ⁻¹' E <;> simp [h5, h6]
    have huniv : (P.restrict A0) Set.univ = (P.withDensity Y') Set.univ :=
      hcyl _ ⟨Set.univ, @MeasurableSet.univ _ (hist B t), ∅, Set.univ, MeasurableSet.univ, by simp⟩
    intro C hC
    have h5 := ext_on_measurableSpace_of_generate_finite mΩ 𝒞 hcyl h𝒢 rfl hpi huniv (g3 _ hC)
    have hCm' := hist_le B hm T _ hC
    rw [Measure.restrict_apply hCm', withDensity_apply _ hCm', Set.inter_comm] at h5
    exact h5
  -- the conditional probability is `0` or `1`
  let H : Set Ω := {ω | 1 / 2 < Y' ω}
  have hH : MeasurableSet[hist B t] H := hY'm measurableSet_Ioi
  have hHT := hist_mono B htT.le _ hH
  have c1 : P (A0 ∩ Hᶜ) = 0 := by
    have hC := @MeasurableSet.inter _ (hist B T) _ _ hA0 (@MeasurableSet.compl _ _ (hist B T) hHT)
    have h1 := hρ _ hC
    rw [← Set.inter_assoc, Set.inter_self] at h1
    have h2 : ∫⁻ ω in A0 ∩ Hᶜ, Y' ω ∂P ≤ ∫⁻ _ in A0 ∩ Hᶜ, (1 / 2) ∂P := by
      refine setLIntegral_mono measurable_const fun ω hω => ?_
      exact not_lt.1 hω.2
    rw [← h1, setLIntegral_const] at h2
    by_contra hne
    have h3 : (1 / 2 : ENNReal) * P (A0 ∩ Hᶜ) < P (A0 ∩ Hᶜ) := by
      have := ENNReal.mul_lt_mul_left hne (measure_ne_top P _) (show (1 / 2 : ENNReal) < 1 by
        rw [one_div]; exact ENNReal.one_half_lt_one)
      simpa [mul_comm] using this
    exact absurd h2 (not_le.2 h3)
  have c2 : P (H \ A0) = 0 := by
    have hC := @MeasurableSet.compl _ _ (hist B T) hA0
    have h1 := hρ _ hC
    rw [Set.inter_compl_self, measure_empty] at h1
    have h2 := (lintegral_eq_zero_iff (hY'm.mono hle le_rfl)).1 h1.symm
    rw [Filter.EventuallyEq, ae_restrict_iff' hA0m.compl] at h2
    refine measure_mono_null ?_ (ae_iff.1 h2)
    rintro ω ⟨h3, h4⟩ h5
    have h6 : Y' ω = 0 := h5 h4
    have h7 : 1 / 2 < Y' ω := h3
    rw [h6] at h7
    exact absurd h7 (not_lt.2 zero_le)
  refine ⟨H, hH, hAA0.trans ?_⟩
  refine ae_eq_set.2 ⟨?_, c2⟩
  rw [Set.sdiff_eq]; exact c1

theorem part_three (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : ∀ ω, Continuous fun t => B t ω) (T : ℝ≥0)
    (τn : ℕ → Ω → ℝ≥0) (τ : Ω → ℝ≥0) (hBM : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (hτn : ∀ n, Measurable (τn n)) (hτ : Measurable τ)
    (hs : ∀ n, IsStopAE P B T (τn n)) (hd : ∀ t, InHist P B T {ω | τ ω ≤ t})
    (hc : ConvLaw P B hB T τn τ) : IsStopAE P B T τ := by
  have := hBM.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  intro t ht
  rcases ht.eq_or_lt with rfl | htT
  · exact hd _
  · exact germ hBM.toIsPreBrownianReal hB hm htT _ fun s h1 h2 =>
      part_two P B hB T τn τ hm hτn hτ hs hd hc t s h1 h2

end brownian

section coin

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

lemma gauss_half (v : ℝ≥0) (hv : v ≠ 0) : gaussianReal 0 v (Set.Ioi 0) = 1 / 2 := by
  have h1 : (gaussianReal 0 v).map (fun x => -x) = gaussianReal 0 v := by
    rw [gaussianReal_map_neg, neg_zero]
  have h2 : gaussianReal 0 v (Set.Iio 0) = gaussianReal 0 v (Set.Ioi 0) := by
    conv_rhs => rw [← h1]
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    congr 1; ext x; simp
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have h3 : gaussianReal 0 v (Set.Iio 0) + gaussianReal 0 v (Set.Ioi 0) = 1 := by
    have h4 : gaussianReal 0 v (Set.Iic 0)ᶜ = gaussianReal 0 v (Set.Ioi 0) := by rw [Set.compl_Iic]
    rw [← h4, measure_congr Iio_ae_eq_Iic, measure_add_measure_compl measurableSet_Iic, measure_univ]
  rw [h2, ← two_mul] at h3
  rw [ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top]
  exact h3

/-- The path with the increments up to time `h` removed. -/
def late (B : ℝ≥0 → Ω → ℝ) (hB : ∀ ω, Continuous fun t => B t ω) (T h : ℝ≥0) (ω : Ω) :
    C(Set.Icc (0 : ℝ≥0) T, ℝ) :=
  ⟨fun s => B (max (s : ℝ≥0) h) ω - B h ω,
    ((hB ω).comp (continuous_subtype_val.max continuous_const)).sub continuous_const⟩

/-- The sign of an early value of Brownian motion is asymptotically independent of the path. -/
lemma sign_half {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hBM : IsPreBrownianReal B P)
    (hB : ∀ ω, Continuous fun t => B t ω) (hm : ∀ t, Measurable (B t)) (T : ℝ≥0) (h : ℕ → ℝ≥0)
    (hpos : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0)) (G : C(Set.Icc (0 : ℝ≥0) T, ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω in {ω | 0 < B (h n) ω}, G (path B hB T ω) ∂P) atTop
      (𝓝 (1 / 2 * ∫ ω, G (path B hB T ω) ∂P)) := by
  let _ : MeasurableSpace C(Set.Icc (0 : ℝ≥0) T, ℝ) := borel _
  have _ : BorelSpace C(Set.Icc (0 : ℝ≥0) T, ℝ) := ⟨rfl⟩
  have hpm : Measurable (path B hB T) := path_meas _ fun s => hm s
  have hlm' : ∀ r, Measurable[MeasurableSpace.comap (shiftB B r) inferInstance] (late B hB T r) := by
    intro r
    refine path_meas _ fun s => ?_
    have e : (fun ω => late B hB T r ω s) = (fun y : ℝ≥0 → ℝ => y (max (s : ℝ≥0) r - r)) ∘ shiftB B r := by
      funext ω
      show B (max (s : ℝ≥0) r) ω - B r ω = B (r + (max (s : ℝ≥0) r - r)) ω - B r ω
      rw [add_tsub_cancel_of_le (le_max_right _ _)]
    rw [e]
    exact (measurable_pi_apply _).comp (comap_measurable _)
  have hlm : ∀ r, Measurable (late B hB T r) := fun r => path_meas _ fun s => (hm _).sub (hm _)
  have hP : ∀ n, P {ω | 0 < B (h n) ω} = 1 / 2 := by
    intro n
    have h1 := hBM.hasLaw_eval (h n)
    rw [← gauss_half (h n) (hpos n).ne', ← h1.map_eq, Measure.map_apply (hm _) measurableSet_Ioi]
    rfl
  have hind : ∀ n, ∫ ω in {ω | 0 < B (h n) ω}, G (late B hB T (h n) ω) ∂P =
      1 / 2 * ∫ ω, G (late B hB T (h n) ω) ∂P := by
    intro n
    rw [int_of_prod _ (late B hB T (h n)) (hlm _) (fun E hE => ?_) G G.continuous.measurable, Measure.real, hP n]
    · norm_num
    · refine (Indep_iff _ _ _).1 (indep_shift hBM (h n)) _ _ ?_ (hlm' _ hE)
      exact meas_hist B le_rfl measurableSet_Ioi
  have hpt : ∀ᵐ ω ∂P, Tendsto (fun n => G (late B hB T (h n) ω)) atTop (𝓝 (G (path B hB T ω))) := by
    filter_upwards [hBM.eval_zero_ae_eq_zero] with ω h0
    have hcont : Continuous fun r => late B hB T r ω := by
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact ((hB ω).comp ((continuous_subtype_val.comp continuous_snd).max continuous_fst)).sub
        ((hB ω).comp continuous_fst)
    have h1 : late B hB T 0 ω = path B hB T ω := by
      ext s
      show B (max (s : ℝ≥0) 0) ω - B 0 ω = B s ω
      rw [h0, sub_zero, max_eq_left zero_le]
    rw [← h1]
    exact ((G.continuous.comp hcont).tendsto 0).comp hh
  have hbd : ∀ r, Integrable (fun ω => G (late B hB T r ω)) P := fun r =>
    Integrable.of_bound (G.continuous.measurable.comp (hlm r)).aestronglyMeasurable ‖G‖
      (Eventually.of_forall fun ω => G.norm_coe_le_norm _)
  have hbp : Integrable (fun ω => G (path B hB T ω)) P :=
    Integrable.of_bound (G.continuous.measurable.comp hpm).aestronglyMeasurable ‖G‖
      (Eventually.of_forall fun ω => G.norm_coe_le_norm _)
  have h1 : Tendsto (fun n => ∫ ω, G (late B hB T (h n) ω) ∂P) atTop (𝓝 (∫ ω, G (path B hB T ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖G‖) (fun n => (hbd _).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => G.norm_coe_le_norm _) hpt
  have h2 : Tendsto (fun n => ∫ ω, ‖G (path B hB T ω) - G (late B hB T (h n) ω)‖ ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P) (F := fun n ω =>
      ‖G (path B hB T ω) - G (late B hB T (h n) ω)‖) (f := fun _ => (0 : ℝ)) (fun _ => ‖G‖ + ‖G‖)
      (fun n => (hbp.sub (hbd _)).norm.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun ω => by
        rw [norm_norm]
        exact (norm_sub_le _ _).trans (add_le_add (G.norm_coe_le_norm _) (G.norm_coe_le_norm _)))
      (by
        filter_upwards [hpt] with ω h3
        have := (tendsto_const_nhds (x := G (path B hB T ω))).sub h3
        rw [sub_self] at this
        simpa using this.norm)
    simpa using this
  have h3 : Tendsto (fun n => ∫ ω in {ω | 0 < B (h n) ω}, G (path B hB T ω) ∂P -
      ∫ ω in {ω | 0 < B (h n) ω}, G (late B hB T (h n) ω) ∂P) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) h2
    rw [← integral_sub hbp.integrableOn (hbd _).integrableOn]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact setIntegral_le_integral (hbp.sub (hbd _)).norm (Eventually.of_forall fun _ => norm_nonneg _)
  have h4 := h3.add (h1.const_mul (1 / 2))
  rw [zero_add] at h4
  refine h4.congr fun n => ?_
  rw [hind n]; ring

theorem part_four (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : ∀ ω, Continuous fun t => B t ω) (T a b : ℝ≥0)
    (C : Set Ω) (τ : Ω → ℝ≥0) (hBM : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (ha : 0 < a)
    (hab : a < b) (hbT : b ≤ T) (hC : MeasurableSet C) (hPC : P C = 1 / 2)
    (hind : ∀ A, MeasurableSet[hist B T] A → P (C ∩ A) = P C * P A) (h1 : ∀ ω ∈ C, τ ω = a)
    (h2 : ∀ ω ∉ C, τ ω = b) :
    ∃ τn : ℕ → Ω → ℝ≥0, (∀ n, IsStop B T (τn n)) ∧ ConvLaw P B hB T τn τ ∧ ¬ IsStopAE P B T τ := by
  classical
  have := hBM.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let _ : MeasurableSpace C(Set.Icc (0 : ℝ≥0) T, ℝ) := borel _
  have _ : BorelSpace C(Set.Icc (0 : ℝ≥0) T, ℝ) := ⟨rfl⟩
  have hpm : Measurable (path B hB T) := path_meas _ fun s => hm s
  have hpm' : Measurable[hist B T] (path B hB T) := path_meas _ fun s => meas_hist B s.2.2
  let h : ℕ → ℝ≥0 := fun n => a / ((n : ℝ≥0) + 1)
  have hpos : ∀ n, 0 < h n := fun n => by positivity
  have hha : ∀ n, h n ≤ a := fun n => div_le_self zero_le (by simp)
  let τn : ℕ → Ω → ℝ≥0 := fun n ω => if 0 < B (h n) ω then a else b
  refine ⟨τn, fun n r hr => ?_, fun F => ?_, fun hstop => ?_⟩
  · rcases lt_or_ge r a with h3 | h3
    · have e : {ω | τn n ω ≤ r} = ∅ := by
        ext ω
        simp only [τn, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        split_ifs
        · exact h3
        · exact h3.trans hab
      rw [e]; exact @MeasurableSet.empty _ (hist B r)
    · rcases lt_or_ge r b with h4 | h4
      · have e : {ω | τn n ω ≤ r} = B (h n) ⁻¹' Set.Ioi 0 := by
          ext ω
          simp only [τn, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
          split_ifs with h5
          · simp [h3, h5]
          · simp [not_le.2 h4, h5]
        rw [e]; exact meas_hist B ((hha n).trans h3) measurableSet_Ioi
      · have e : {ω | τn n ω ≤ r} = Set.univ := by
          ext ω
          simp only [τn, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          split_ifs
          · exact h3
          · exact h4
        rw [e]; exact @MeasurableSet.univ _ (hist B r)
  · let Fa : C(Set.Icc (0 : ℝ≥0) T, ℝ) →ᵇ ℝ := F.compContinuous ⟨fun w => (w, a), by fun_prop⟩
    let Fb : C(Set.Icc (0 : ℝ≥0) T, ℝ) →ᵇ ℝ := F.compContinuous ⟨fun w => (w, b), by fun_prop⟩
    have hbp : ∀ G : C(Set.Icc (0 : ℝ≥0) T, ℝ) →ᵇ ℝ, Integrable (fun ω => G (path B hB T ω)) P := fun G =>
      Integrable.of_bound (G.continuous.measurable.comp hpm).aestronglyMeasurable ‖G‖
        (Eventually.of_forall fun ω => G.norm_coe_le_norm _)
    -- splitting along an event
    have split : ∀ (A : Set Ω) (σ : Ω → ℝ≥0), MeasurableSet A → (∀ ω ∈ A, σ ω = a) → (∀ ω ∉ A, σ ω = b) →
        ∫ ω, F (path B hB T ω, σ ω) ∂P = ∫ ω in A, Fa (path B hB T ω) ∂P +
          (∫ ω, Fb (path B hB T ω) ∂P - ∫ ω in A, Fb (path B hB T ω) ∂P) := by
      intro A σ hA h3 h4
      have e : (fun ω => F (path B hB T ω, σ ω)) = fun ω => A.indicator (fun ω => Fa (path B hB T ω)) ω +
          Aᶜ.indicator (fun ω => Fb (path B hB T ω)) ω := by
        funext ω
        by_cases h5 : ω ∈ A
        · simp [h5, h3 ω h5, Fa]
        · simp [h5, h4 ω h5, Fb]
      rw [e, integral_add ((hbp Fa).indicator hA) ((hbp Fb).indicator hA.compl), integral_indicator hA,
        integral_indicator hA.compl, ← integral_add_compl hA (hbp Fb)]
      ring
    have hcoin : ∀ G : C(Set.Icc (0 : ℝ≥0) T, ℝ) →ᵇ ℝ, ∫ ω in C, G (path B hB T ω) ∂P =
        1 / 2 * ∫ ω, G (path B hB T ω) ∂P := by
      intro G
      rw [int_of_prod C (path B hB T) hpm (fun E hE => hind _ (hpm' hE)) G G.continuous.measurable,
        Measure.real, hPC]
      norm_num
    rw [split C τ hC h1 h2, hcoin, hcoin]
    have h5 : ∀ n, ∫ ω, F (path B hB T ω, τn n ω) ∂P = ∫ ω in {ω | 0 < B (h n) ω}, Fa (path B hB T ω) ∂P +
        (∫ ω, Fb (path B hB T ω) ∂P - ∫ ω in {ω | 0 < B (h n) ω}, Fb (path B hB T ω) ∂P) := by
      intro n
      refine split _ _ ((hm _) measurableSet_Ioi) (fun ω h6 => if_pos h6) (fun ω h6 => if_neg h6)
    simp only [h5]
    have hs := fun G => sign_half hBM.toIsPreBrownianReal hB hm T h hpos (small a) G
    exact (hs Fa).add (tendsto_const_nhds.sub (hs Fb))
  · obtain ⟨A', hA', he⟩ := hstop a (hab.le.trans hbT)
    have e : {ω | τ ω ≤ a} = C := by
      ext ω
      by_cases h5 : ω ∈ C
      · simp [h5, h1 ω h5]
      · simp [h5, h2 ω h5, hab]
    rw [e] at he
    have h6 := hind A' (hist_mono B (hab.le.trans hbT) _ hA')
    have h7 : P (C ∩ A') = P C := by
      have : (C ∩ A' : Set Ω) =ᵐ[P] (C ∩ C : Set Ω) := EventuallyEq.rfl.inter he.symm
      rw [measure_congr this, Set.inter_self]
    rw [h7, ← measure_congr he, hPC] at h6
    have h8 := congrArg ENNReal.toReal h6
    norm_num at h8

end coin

section switch

/-- The process that stays at `0` up to time `c` and then moves up or down with slope `1`. -/
noncomputable def sw (c : ℝ≥0) (t : ℝ≥0) (ω : Bool) : ℝ := (if ω then 1 else -1) * max ((t : ℝ) - c) 0

lemma sw_early {c t : ℝ≥0} (h : t ≤ c) : sw c t = fun _ => 0 := by
  funext ω
  have : (t : ℝ) ≤ c := by exact_mod_cast h
  rw [sw, max_eq_right (by linarith), mul_zero]

lemma sw_late {c t : ℝ≥0} (h : c < t) : MeasurableSpace.comap (sw c t) inferInstance = ⊤ := by
  refine le_antisymm le_top fun A _ => ?_
  have h1 : (0 : ℝ) < (t : ℝ) - c := by have : (c : ℝ) < t := by exact_mod_cast h
                                        linarith
  have hinj : Function.Injective (sw c t) := by
    intro x y hxy
    simp only [sw, max_eq_left h1.le] at hxy
    cases x <;> cases y <;> simp at hxy ⊢ <;> linarith
  exact ⟨sw c t '' A, (Set.toFinite _).measurableSet, hinj.preimage_image A⟩

lemma hist_early {c t : ℝ≥0} (h : t ≤ c) : hist (sw c) t = ⊥ := by
  refine le_antisymm (iSup₂_le fun s hs => ?_) bot_le
  rw [sw_early (hs.trans h), MeasurableSpace.comap_const]

lemma hist_late {c t : ℝ≥0} (h : c < t) : hist (sw c) t = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← sw_late h]
  exact (meas_hist (sw c) le_rfl).comap_le

lemma hist_sw (c t : ℝ≥0) : hist (sw c) t = MeasurableSpace.comap (sw c t) inferInstance := by
  rcases le_or_gt t c with h | h
  · rw [hist_early h, sw_early h, MeasurableSpace.comap_const]
  · rw [hist_late h, sw_late h]

lemma sw_lip (c : ℝ≥0) (ω : Bool) : LipschitzWith 1 fun t => sw c t ω := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, NNReal.dist_eq]
  have h1 : |max ((x : ℝ) - c) 0 - max ((y : ℝ) - c) 0| ≤ |(x : ℝ) - y| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
    congr 1; ring
  have h2 : |(if ω then (1 : ℝ) else -1)| = 1 := by cases ω <;> simp
  simp only [sw]
  rw [← mul_sub, abs_mul, h2, one_mul]
  exact h1

theorem part_one (T : ℝ≥0) (hT : 0 < T) : ∃ (P : Measure Bool) (B : ℝ≥0 → Bool → ℝ)
    (hB : ∀ ω, Continuous fun t => B t ω) (τn : ℕ → Bool → ℝ≥0) (τ : Bool → ℝ≥0),
      IsProbabilityMeasure P ∧ (∀ ω, B 0 ω = 0) ∧ (∀ ω, LipschitzWith 1 fun t => B t ω) ∧ IsMarkov P B ∧
      (∀ n, IsStop B T (τn n)) ∧ (∀ ω, τ ω ≤ T) ∧ (∀ t, MeasurableSet[hist B T] {ω | τ ω ≤ t}) ∧
      ConvLaw P B hB T τn τ ∧ ¬ IsStopAE P B T τ := by
  let c : ℝ≥0 := T / 2
  have hc : 0 < c := by positivity
  have hcT : c < T := NNReal.half_lt_self hT.ne'
  let P : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hB : ∀ ω, Continuous fun t => sw c t ω := fun ω => (sw_lip c ω).continuous
  let τn : ℕ → Bool → ℝ≥0 := fun n ω => if ω then c + c / ((n : ℝ≥0) + 1) else T
  let τ : Bool → ℝ≥0 := fun ω => if ω then c else T
  refine ⟨P, sw c, hB, τn, τ, hP, fun ω => ?_, sw_lip c, fun s t _ E _ => ?_, fun n r hr => ?_, fun ω => ?_,
    fun t => ?_, fun F => ?_, fun hstop => ?_⟩
  · rw [sw_early zero_le]
  · rw [hist_sw]
  · rcases le_or_gt r c with h | h
    · have e : {ω | τn n ω ≤ r} = ∅ := by
        ext ω
        simp only [τn, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        split_ifs
        · exact h.trans_lt (lt_add_of_pos_right _ (by positivity))
        · exact h.trans_lt hcT
      rw [e]; exact @MeasurableSet.empty _ (hist (sw c) r)
    · rw [hist_late h]; trivial
  · simp only [τ]
    split_ifs
    · exact hcT.le
    · exact le_rfl
  · rw [hist_late hcT]; trivial
  · refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
      (fun n => Measurable.of_discrete.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun ω => F.norm_coe_le_norm _) (Eventually.of_forall fun ω => ?_)
    have h1 : Tendsto (fun n => τn n ω) atTop (𝓝 (τ ω)) := by
      cases ω
      · simp only [τn, τ]; exact tendsto_const_nhds
      · simp only [τn, τ, if_true]
        simpa using (small c).const_add c
    exact (F.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds h1)
  · obtain ⟨A', hA', he⟩ := hstop c hcT.le
    rw [hist_early le_rfl, MeasurableSpace.measurableSet_bot_iff] at hA'
    have hall : ∀ ω, (ω ∈ {ω | τ ω ≤ c}) = (ω ∈ A') := by
      intro ω
      by_contra hne
      have h1 : P {ω | ¬ ((ω ∈ {ω | τ ω ≤ c}) = (ω ∈ A'))} = 0 := ae_iff.1 he
      have h2 : P {ω} = 0 := measure_mono_null (Set.singleton_subset_iff.2 hne) h1
      cases ω <;> simp [P] at h2
    have h1 : true ∈ A' := by rw [← hall true]; simp [τ]
    have h2 : false ∉ A' := by rw [← hall false]; simp [τ, hcT]
    rcases hA' with rfl | rfl
    · exact h1
    · exact h2 trivial

end switch

end OMA.P_mo_234787_c2

open OMA.P_mo_234787_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_234787_c2.main := by
  refine ⟨part_one, ?_, ?_, ?_⟩
  · intro Ω _ P _ B hB T τn τ hm hτn hτ hs hd hc t s hts hsT
    exact part_two P B hB T τn τ hm hτn hτ hs hd hc t s hts hsT
  · intro Ω _ P B hB T τn τ hBM hm hτn hτ hs hd hc
    exact part_three P B hB T τn τ hBM hm hτn hτ hs hd hc
  · intro Ω _ P B hB T a b C τ hBM hm ha hab hbT hC hPC hind h1 h2
    exact part_four P B hB T a b C τ hBM hm ha hab hbT hC hPC hind h1 h2
