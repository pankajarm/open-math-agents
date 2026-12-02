import OMAStatements.S_mo_444945
import Mathlib

namespace OMA.W219b

open MeasureTheory Filter Topology Pointwise

abbrev E : Type := Fin 1 → ℝ

/-- the rational constant vectors -/
def iq : ℚ →+ E where
  toFun q := fun _ => (q : ℝ)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

theorem iq_inj (q : ℚ) (h : iq q = 0) : q = 0 := by
  have := congrFun h 0
  simpa [iq] using this

/-- a Vitali set -/
def V : Set E := Set.range (fun c : E ⧸ iq.range => Quotient.out c)

theorem V_cover (x : E) : ∃ q : ℚ, x + iq q ∈ V := by
  obtain ⟨⟨h, q, rfl⟩, hh⟩ := QuotientAddGroup.mk_out_eq_add iq.range x
  exact ⟨q, ⟨_, hh⟩⟩

theorem V_sep (a b : E) (ha : a ∈ V) (hb : b ∈ V) (q : ℚ) (h : a - b = iq q) : q = 0 := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  have hcd : c = d := by
    have h1 : ((Quotient.out c : E) : E ⧸ iq.range) = ((Quotient.out d : E) : E ⧸ iq.range) := by
      rw [QuotientAddGroup.eq]
      refine ⟨-q, ?_⟩
      rw [map_neg, ← h]; abel
    simpa using h1
  subst hcd
  apply iq_inj
  rw [← h]; simp

theorem V_inner (K : Set E) (hK : MeasurableSet K) (hKV : K ⊆ V) : volume K = 0 := by
  by_contra hne
  have hnh : K - K ∈ 𝓝 (0 : E) := Measure.sub_mem_nhds_zero_of_addHaar_pos volume K hK (pos_iff_ne_zero.2 hne)
  have ht : Tendsto (fun n : ℕ => iq (1 / ((n : ℚ) + 1))) atTop (𝓝 (0 : E)) := by
    rw [tendsto_pi_nhds]
    intro i
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [iq] using this
  obtain ⟨n, hn⟩ := (ht.eventually hnh).exists
  obtain ⟨a, ha, b, hb, hab⟩ := hn
  have := V_sep a b (hKV ha) (hKV hb) _ hab
  have h2 : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by positivity
  linarith

theorem V_outer : volume V ≠ 0 := by
  intro h0
  have hU : (Set.univ : Set E) = ⋃ q : ℚ, (fun x => x + iq q) ⁻¹' V := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_preimage, true_iff]
    exact V_cover x
  have : volume (Set.univ : Set E) = 0 := by
    rw [hU, measure_iUnion_null_iff]
    intro q
    rw [measure_preimage_add_right]; exact h0
  simp at this


theorem abs2 {α : Type} {m m0 : MeasurableSpace α} (μ : Measure α) (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)]
    (hset : ∀ s, MeasurableSet[m0] s → μ s < ⊤ → ∃ t, MeasurableSet[m] t ∧ s =ᵐ[μ] t)
    (f : α → ℝ) (hf : Integrable f μ) : ∃ f' : α → ℝ, StronglyMeasurable[m] f' ∧ f =ᵐ[μ] f' := by
  refine ⟨μ[f|m], stronglyMeasurable_condExp, ?_⟩
  refine Integrable.ae_eq_of_forall_setIntegral_eq f _ hf integrable_condExp ?_
  intro s hs hfin
  obtain ⟨t, ht, hst⟩ := hset s hs hfin
  rw [setIntegral_congr_set hst, setIntegral_congr_set hst, setIntegral_condExp hm hf ht]

noncomputable def ms : OuterMeasure E := OuterMeasure.restrict Vᶜ volume.toOuterMeasure

theorem ms_apply (t : Set E) : ms t = volume (t ∩ Vᶜ) := by
  simp [ms, OuterMeasure.restrict_apply]

noncomputable abbrev sg : MeasurableSpace E := ms.caratheodory

noncomputable def mu : @Measure E sg := @OuterMeasure.toMeasure E sg ms le_rfl

theorem sg_iff (s : Set E) : MeasurableSet[sg] s ↔ ∀ t, ms t = ms (t ∩ s) + ms (t \ s) :=
  OuterMeasure.isCaratheodory_iff ms

theorem mu_apply (s : Set E) (hs : MeasurableSet[sg] s) : mu s = ms s :=
  @toMeasure_apply E sg ms le_rfl s hs

theorem le_sg : (MeasurableSpace.pi : MeasurableSpace E) ≤ sg := by
  intro s hs
  rw [sg_iff]
  intro t
  simp only [ms_apply]
  have h := le_toOuterMeasure_caratheodory (volume : Measure E) s hs (t ∩ Vᶜ)
  simp only [Measure.toOuterMeasure_apply] at h
  have e1 : t ∩ s ∩ Vᶜ = t ∩ Vᶜ ∩ s := by ext; simp; tauto
  have e2 : (t \ s) ∩ Vᶜ = (t ∩ Vᶜ) \ s := by ext; simp; tauto
  rw [e1, e2]; exact h

theorem ms_std (L : Set E) (hL : MeasurableSet L) : ms L = volume L := by
  rw [ms_apply]
  apply le_antisymm (measure_mono Set.inter_subset_left)
  have hn : volume (L \ toMeasurable volume (L ∩ Vᶜ)) = 0 := by
    apply V_inner _ (hL.diff (measurableSet_toMeasurable _ _))
    intro x hx
    by_contra hxV
    exact hx.2 (subset_toMeasurable _ _ ⟨hx.1, hxV⟩)
  calc volume L ≤ volume (L ∩ toMeasurable volume (L ∩ Vᶜ))
        + volume (L \ toMeasurable volume (L ∩ Vᶜ)) := measure_le_inter_add_sdiff _ _ _
    _ ≤ volume (toMeasurable volume (L ∩ Vᶜ)) + 0 := by
        rw [hn]; gcongr; exact Set.inter_subset_right
    _ = volume (L ∩ Vᶜ) := by rw [add_zero, measure_toMeasurable]

theorem null_sg (s : Set E) (h : ms s = 0) : MeasurableSet[sg] s := by
  rw [sg_iff]
  intro t
  apply le_antisymm (measure_le_inter_add_sdiff _ _ _)
  have : ms (t ∩ s) = 0 := measure_mono_null Set.inter_subset_right h
  rw [this, zero_add]
  exact measure_mono Set.sdiff_subset

theorem trim_eq : mu.trim le_sg = volume := by
  ext s hs
  rw [trim_measurableSet_eq le_sg hs, mu_apply s (le_sg s hs), ms_std s hs]

theorem set_rep (s : Set E) (hs : MeasurableSet[sg] s) (hfin : mu s < ⊤) :
    ∃ t, MeasurableSet t ∧ s =ᵐ[mu] t := by
  rw [mu_apply s hs] at hfin
  set T := toMeasurable volume (s ∩ Vᶜ) with hT
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hTs : MeasurableSet[sg] T := le_sg T hTm
  have hsub : s ∩ Vᶜ ⊆ T := subset_toMeasurable _ _
  refine ⟨T, hTm, ?_⟩
  rw [ae_eq_set]
  constructor
  · rw [mu_apply _ (@MeasurableSet.diff E sg _ _ hs hTs), ms_apply]
    have : s \ T ∩ Vᶜ = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩, h3⟩
      exact h2 (hsub ⟨h1, h3⟩)
    rw [this]; simp
  · rw [mu_apply _ (@MeasurableSet.diff E sg _ _ hTs hs)]
    have hc := (sg_iff s).1 hs T
    have h1 : ms T ≤ ms s := by
      rw [ms_apply, ms_apply]
      calc volume (T ∩ Vᶜ) ≤ volume T := measure_mono Set.inter_subset_left
        _ = volume (s ∩ Vᶜ) := measure_toMeasurable _
    have h2 : ms (T ∩ s) = ms s := by
      rw [ms_apply, ms_apply]
      congr 1
      ext x
      simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h2, h3⟩
      · rintro ⟨h2, h3⟩; exact ⟨⟨hsub ⟨h2, h3⟩, h2⟩, h3⟩
    rw [h2] at hc
    rw [hc] at h1
    by_contra hne
    have : ms s < ms s + ms (T \ s) := ENNReal.lt_add_right hfin.ne hne
    exact absurd h1 (not_le.2 this)

theorem V_shift_disj : (fun x : E => x + iq 1) '' V ∩ Vᶜ = (fun x : E => x + iq 1) '' V := by
  apply Set.inter_eq_left.2
  rintro _ ⟨v, hv, rfl⟩ hV
  have := V_sep (v + iq 1) v hV hv 1 (by simp)
  exact one_ne_zero this

end OMA.W219b

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_444945.main := by
  intro H
  have hV0 : OMA.W219b.ms OMA.W219b.V = 0 := by
    rw [OMA.W219b.ms_apply]; simp
  have hVm := OMA.W219b.null_sg _ hV0
  have : SigmaFinite (OMA.W219b.mu.trim OMA.W219b.le_sg) := by
    rw [OMA.W219b.trim_eq]; infer_instance
  refine absurd (H 1 OMA.W219b.sg OMA.W219b.mu ?_ ?_ ?_ OMA.W219b.V (OMA.W219b.iq 1) hVm) ?_
  · intro f hf hc
    have hi : Integrable f (OMA.W219b.mu.trim OMA.W219b.le_sg) := by
      rw [OMA.W219b.trim_eq]; exact hf.integrable_of_hasCompactSupport hc
    refine ⟨integrable_of_integrable_trim OMA.W219b.le_sg hi, ?_⟩
    rw [integral_trim OMA.W219b.le_sg hf.stronglyMeasurable, OMA.W219b.trim_eq]
    rfl
  · intro f hf ε hε
    obtain ⟨f', hf'm, hff'⟩ := OMA.W219b.abs2 OMA.W219b.mu OMA.W219b.le_sg
      OMA.W219b.set_rep f hf
    have hi : Integrable f' (OMA.W219b.mu.trim OMA.W219b.le_sg) :=
      (hf.congr hff').trim OMA.W219b.le_sg hf'm
    rw [OMA.W219b.trim_eq] at hi
    obtain ⟨g, hgc, hgi, hgcont, -⟩ := hi.exists_hasCompactSupport_integral_sub_le (half_pos hε)
    refine ⟨g, hgcont, hgc, ?_⟩
    have e1 : ∫ x, |f x - g x| ∂OMA.W219b.mu = ∫ x, ‖f' x - g x‖ ∂OMA.W219b.mu := by
      apply integral_congr_ae
      filter_upwards [hff'] with x hx
      rw [hx, Real.norm_eq_abs]
    have e2 : ∫ x, ‖f' x - g x‖ ∂OMA.W219b.mu
        = ∫ x, ‖f' x - g x‖ ∂(OMA.W219b.mu.trim OMA.W219b.le_sg) :=
      integral_trim OMA.W219b.le_sg (f := fun x => ‖f' x - g x‖)
        (hf'm.sub hgcont.stronglyMeasurable).norm
    rw [e1, e2, OMA.W219b.trim_eq]
    linarith
  · intro A B hAB hB hB0
    apply OMA.W219b.null_sg
    rw [OMA.W219b.mu_apply _ hB] at hB0
    exact measure_mono_null hAB hB0
  · rintro ⟨hm, he⟩
    rw [OMA.W219b.mu_apply _ hVm, hV0, OMA.W219b.mu_apply _ hm, OMA.W219b.ms_apply,
      OMA.W219b.V_shift_disj, Set.image_add_right, measure_preimage_add_right] at he
    exact OMA.W219b.V_outer he.symm
