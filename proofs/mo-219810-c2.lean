import OMAStatements.S_mo_219810_c2
import Mathlib

namespace W30E
open MeasureTheory Set Filter Topology ProbabilityTheory

/-- A strictly convex function has different derivatives at different points. -/
lemma deriv_inj {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E} {φ : E → ℝ}
    (h : StrictConvexOn ℝ Ω φ) {p q : E} (hp : p ∈ Ω) (hq : q ∈ Ω) {L : E →L[ℝ] ℝ}
    (h1 : HasFDerivAt φ L p) (h2 : HasFDerivAt φ L q) : p = q := by
  by_contra hne
  let g : ℝ → E := fun t => p + t • (q - p)
  have hg : ∀ t, HasDerivAt g (q - p) t := fun t => by
    simpa [g] using ((hasDerivAt_id t).smul_const (q - p)).const_add p
  have g0 : g 0 = p := by simp [g]
  have g1 : g 1 = q := by simp [g]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Ω := fun t ht => by
    have := h.1 hp hq (sub_nonneg.2 ht.2) ht.1 (by ring)
    convert this using 1
    simp only [g]; module
  have hψ : StrictConvexOn ℝ (Icc 0 1) (φ ∘ g) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have hgxy : g x ≠ g y := by
      intro e
      have : (x - y) • (q - p) = 0 := by
        have e' : p + x • (q - p) = p + y • (q - p) := e
        rw [sub_smul, add_left_cancel e', sub_self]
      rcases smul_eq_zero.1 this with h | h
      · exact hxy (sub_eq_zero.1 h)
      · exact hne (sub_eq_zero.1 h).symm
    have := h.2 (hmem x hx) (hmem y hy) hgxy ha hb hab
    have e : g (a • x + b • y) = a • g x + b • g y := by
      simp only [g, smul_eq_mul]
      rw [smul_add, smul_add, smul_smul, smul_smul, add_smul, add_add_add_comm, ← add_smul a b p, hab, one_smul]
    simpa only [Function.comp, e] using this
  have d0 : HasDerivAt (φ ∘ g) (L (q - p)) 0 := (g0 ▸ h1 : HasFDerivAt φ L (g 0)).comp_hasDerivAt 0 (hg 0)
  have d1 : HasDerivAt (φ ∘ g) (L (q - p)) 1 := (g1 ▸ h2 : HasFDerivAt φ L (g 1)).comp_hasDerivAt 1 (hg 1)
  have l1 := hψ.lt_slope_of_hasDerivAt (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos d0
  have l2 := hψ.slope_lt_of_hasDerivAt (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos d1
  exact lt_asymm l1 l2

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- No atoms, and `s` is a function of `u`. -/
lemma no_atoms {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (vol : Measure E) [NullSingletonClass vol] {Ω : Set E} (hΩ : MeasurableSet Ω) {s : X → E} {φ : E → ℝ}
    (hs : MeasurePreserving s μ (vol.restrict Ω)) (hφ : StrictConvexOn ℝ Ω φ) {V : Type} {u : X → V}
    (L : V → (E →L[ℝ] ℝ)) (hL : ∀ᵐ x ∂μ, HasFDerivAt φ (L (u x)) (s x)) :
    (∀ c, μ {x | u x = c} = 0) ∧ ∃ N : Set X, μ N = 0 ∧ ∀ x ∉ N, ∀ y ∉ N, u x = u y → s x = s y := by
  have hin : ∀ᵐ x ∂μ, s x ∈ Ω := by
    have h := ae_restrict_mem (μ := vol) hΩ
    rw [← hs.map_eq] at h
    exact ae_of_ae_map hs.aemeasurable h
  let N : Set X := {x | ¬ (s x ∈ Ω ∧ HasFDerivAt φ (L (u x)) (s x))}
  have hN : μ N = 0 := hin.and hL
  have hinj : ∀ x ∉ N, ∀ y ∉ N, u x = u y → s x = s y := by
    intro x hx y hy hxy
    obtain ⟨a1, a2⟩ := not_not.1 hx
    obtain ⟨b1, b2⟩ := not_not.1 hy
    rw [hxy] at a2
    exact deriv_inj hφ a1 b1 a2 b2
  refine ⟨fun c => ?_, N, hN, hinj⟩
  by_cases h : ∃ x, x ∉ N ∧ u x = c
  · obtain ⟨x, hx, rfl⟩ := h
    have h0 : μ (s ⁻¹' {s x}) = 0 := by
      rw [hs.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
      exact measure_singleton _
    refine measure_mono_null (t := N ∪ s ⁻¹' {s x}) (fun y hy => ?_) (measure_union_null hN h0)
    by_cases hyN : y ∈ N
    · exact Or.inl hyN
    · exact Or.inr (hinj y hyN x hx hy)
  · refine measure_mono_null (fun y hy => ?_) hN
    by_contra hyN
    exact h ⟨y, hyN, hy⟩

/-- In dimension 1 a convex function that is not strictly convex is affine on an interval. -/
lemma affine_piece {φ : ℝ → ℝ} (h : ConvexOn ℝ (Ioo 0 1) φ) (hn : ¬ StrictConvexOn ℝ (Ioo 0 1) φ) :
    ∃ x ∈ Ioo (0 : ℝ) 1, ∃ y ∈ Ioo (0 : ℝ) 1, x < y ∧ ∃ c, ∀ t ∈ Ioo x y, φ t = φ x + c * (t - x) := by
  by_contra hcon
  push Not at hcon
  refine hn (LinearOrder.strictConvexOn_of_lt h.1 fun x hx y hy hxy a b ha hb hab => ?_)
  refine lt_of_le_of_ne (h.2 hx hy ha.le hb.le hab) fun he => ?_
  obtain ⟨t, ht, hne⟩ := hcon x hx y hy hxy ((φ y - φ x) / (y - x))
  apply hne
  have hd : 0 < y - x := sub_pos.2 hxy
  simp only [smul_eq_mul] at he
  set z := a * x + b * y with hz
  have ha' : a = 1 - b := by linarith
  have hzx : z - x = b * (y - x) := by rw [hz, ha']; ring
  have hzy : y - z = a * (y - x) := by rw [hz, ha']; ring
  have hxz : x < z := by have := mul_pos hb hd; linarith
  have hzy' : z < y := by have := mul_pos ha hd; linarith
  have hz1 : z ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans hxz, hzy'.trans hy.2⟩
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
  have hzv : φ z = φ x + (φ y - φ x) / (y - x) * (z - x) := by
    rw [he, hzx, ha']; field_simp; ring
  have three : ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo (0 : ℝ) 1, ∀ r, p < r → r < q →
      (q - p) * φ r ≤ (q - r) * φ p + (r - p) * φ q := by
    intro p hp q hq r h1 h2
    have hpq : 0 < q - p := by linarith
    have n1 : 0 ≤ (q - r) / (q - p) := div_nonneg (by linarith) hpq.le
    have n2 : 0 ≤ (r - p) / (q - p) := div_nonneg (by linarith) hpq.le
    have := h.2 hp hq n1 n2 (by field_simp; ring)
    simp only [smul_eq_mul] at this
    have e : (q - r) / (q - p) * p + (r - p) / (q - p) * q = r := by field_simp; ring
    rw [e] at this
    have h3 := mul_le_mul_of_nonneg_left this hpq.le
    refine h3.trans_eq ?_
    field_simp
  set c := (φ y - φ x) / (y - x) with hc
  have hyv : φ y = φ x + c * (y - x) := by rw [hc]; field_simp; ring
  have up := three x hx y hy t ht.1 ht.2
  have up' : φ t ≤ φ x + c * (t - x) := by
    rw [hyv] at up
    have : (y - x) * φ t ≤ (y - x) * (φ x + c * (t - x)) := by linarith
    exact le_of_mul_le_mul_left this hd
  refine le_antisymm up' ?_
  rcases lt_trichotomy t z with h1 | h1 | h1
  · have := three t ht1 y hy z h1 hzy'
    rw [hyv, hzv] at this
    have h2 : (y - z) * (φ x + c * (t - x)) ≤ (y - z) * φ t := by linarith
    exact le_of_mul_le_mul_left h2 (by linarith)
  · rw [h1, hzv]
  · have := three x hx t ht1 z hxz h1
    rw [hzv] at this
    have h2 : (z - x) * (φ x + c * (t - x)) ≤ (z - x) * φ t := by linarith
    exact le_of_mul_le_mul_left h2 (by linarith)

lemma strict_of_no_atoms {u s : X → ℝ} {φ : ℝ → ℝ}
    (hs : MeasurePreserving s μ (volume.restrict (Ioo 0 1))) (h : ConvexOn ℝ (Ioo 0 1) φ)
    (hu : ∀ᵐ x ∂μ, HasDerivAt φ (u x) (s x)) (hat : ∀ c, μ {x | u x = c} = 0) :
    StrictConvexOn ℝ (Ioo 0 1) φ := by
  by_contra hn
  obtain ⟨x, hx, y, hy, hxy, c, hc⟩ := affine_piece h hn
  have h1 : μ (s ⁻¹' Ioo x y) = 0 := by
    refine measure_mono_null (t := {a | ¬ HasDerivAt φ (u a) (s a)} ∪ {a | u a = c}) (fun a ha => ?_)
      (measure_union_null hu (hat c))
    by_cases hd : HasDerivAt φ (u a) (s a)
    · right
      have h2 : HasDerivAt (fun t => φ x + c * (t - x)) c (s a) := by
        simpa using (((hasDerivAt_id (s a)).sub_const x).const_mul c).const_add (φ x)
      have h3 : φ =ᶠ[𝓝 (s a)] fun t => φ x + c * (t - x) :=
        eventually_of_mem (isOpen_Ioo.mem_nhds ha) hc
      exact hd.unique (h2.congr_of_eventuallyEq h3)
    · exact Or.inl hd
  rw [hs.measure_preimage measurableSet_Ioo.nullMeasurableSet, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.2 (Ioo_subset_Ioo hx.1.le hy.2.le), Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

/-- The distribution function of an atomless law transports it to the uniform law. -/
lemma uniform (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ c, ν {c} = 0) :
    Continuous (cdf ν) ∧ MeasurePreserving (cdf ν) ν (volume.restrict (Ioo 0 1)) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∃ q, cdf ν q = t := by
  have hcont : Continuous (cdf ν) := by
    rw [continuous_iff_continuousAt]
    intro x
    have h1 : (cdf ν).measure {x} = 0 := by rw [measure_cdf]; exact hν x
    rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at h1
    have h2 := (cdf ν).mono.leftLim_le (le_refl x)
    rw [(cdf ν).mono.continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
    linarith
  have hivt : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ q, cdf ν q = t := fun t ht =>
    mem_range_of_exists_le_of_exists_ge hcont
      (((tendsto_cdf_atBot ν).eventually (gt_mem_nhds ht.1)).exists.imp fun _ h => h.le)
      (((tendsto_cdf_atTop ν).eventually (lt_mem_nhds ht.2)).exists.imp fun _ h => h.le)
  refine ⟨hcont, ⟨hcont.measurable, ?_⟩, hivt⟩
  have : IsProbabilityMeasure (ν.map (cdf ν)) := Measure.isProbabilityMeasure_map hcont.measurable.aemeasurable
  have hsing : ∀ q, ν (Iic q) = ENNReal.ofReal (cdf ν q) := fun q => (ofReal_cdf ν q).symm
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply hcont.measurable measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge a 0 with h0 | h0
  · have e1 : cdf ν ⁻¹' Iic a = ∅ := by
      ext y; simpa using h0.trans_le (cdf_nonneg ν y)
    have e2 : Iic a ∩ Ioo (0 : ℝ) 1 = ∅ := by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]; rintro ⟨h1, h2, -⟩; linarith
    rw [e1, e2]; simp
  rcases lt_or_ge a 1 with h1 | h1
  · have hv : volume (Iic a ∩ Ioo (0 : ℝ) 1) = ENNReal.ofReal a := by
      have : Iic a ∩ Ioo (0 : ℝ) 1 = Ioc 0 a := by
        ext y; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_lt h1⟩⟩
      rw [this, Real.volume_Ioc, sub_zero]
    rw [hv]
    refine le_antisymm ?_ ?_
    · have hle : ∀ t, a < t → t < 1 → ν (cdf ν ⁻¹' Iic a) ≤ ENNReal.ofReal t := by
        intro t hat ht1
        obtain ⟨q, hq⟩ := hivt t ⟨h0.trans_lt hat, ht1⟩
        rw [← hq, ← hsing]
        refine measure_mono fun y hy => ?_
        by_contra hlt
        have h2 := (cdf ν).mono (not_le.1 hlt).le
        have h3 : cdf ν y ≤ a := hy
        rw [hq] at h2
        linarith
      have hlim : Tendsto (fun t => ENNReal.ofReal t) (𝓝[>] a) (𝓝 (ENNReal.ofReal a)) :=
        (ENNReal.continuous_ofReal.tendsto a).mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT h1] with t ht
      exact hle t ht.1 ht.2
    · rcases h0.eq_or_lt with rfl | h0
      · simp
      · obtain ⟨q, hq⟩ := hivt a ⟨h0, h1⟩
        rw [← hq, ← hsing]
        exact measure_mono fun y hy => (cdf ν).mono hy
  · have e1 : cdf ν ⁻¹' Iic a = univ := by
      ext y; simpa using (cdf_le_one ν y).trans h1
    have e2 : Iic a ∩ Ioo (0 : ℝ) 1 = Ioo 0 1 := inter_eq_right.2 fun y hy => hy.2.le.trans h1
    rw [e1, e2, measure_univ, Real.volume_Ioo]; simp

/-- The primitive of a strictly increasing function on `(0,1)` is strictly convex. -/
lemma primitive_strict {Q : ℝ → ℝ} (hQ : StrictMonoOn Q (Ioo 0 1)) :
    StrictConvexOn ℝ (Ioo 0 1) (fun t => ∫ r in (1 / 2 : ℝ)..t, Q r) := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hint : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1, IntervalIntegrable Q volume a b := fun a ha b hb =>
    (hQ.monotoneOn.mono (OrdConnected.uIcc_subset ordConnected_Ioo ha hb)).intervalIntegrable
  have hdiff : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1,
      (∫ r in (1 / 2 : ℝ)..b, Q r) - (∫ r in (1 / 2 : ℝ)..a, Q r) = ∫ r in a..b, Q r := fun a ha b hb =>
    intervalIntegral.integral_interval_sub_left (hint _ hhalf _ hb) (hint _ hhalf _ ha)
  have upper : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1, a ≤ b → ∫ r in a..b, Q r ≤ (b - a) * Q b := by
    intro a ha b hb hab
    have := intervalIntegral.integral_mono_on hab (hint a ha b hb) (intervalIntegrable_const (c := Q b))
      fun r hr => hQ.monotoneOn ⟨ha.1.trans_le hr.1, hr.2.trans_lt hb.2⟩ hb hr.2
    simpa using this
  have lower : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1, a ≤ b → (b - a) * Q a ≤ ∫ r in a..b, Q r := by
    intro a ha b hb hab
    have := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := Q a)) (hint a ha b hb)
      fun r hr => hQ.monotoneOn ha ⟨ha.1.trans_le hr.1, hr.2.trans_lt hb.2⟩ hr.1
    simpa using this
  refine strictConvexOn_of_slope_strict_mono_adjacent (convex_Ioo 0 1) fun {x y z} hx hz hxy hyz => ?_
  have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans hxy, hyz.trans hz.2⟩
  rw [hdiff x hx y hy, hdiff y hy z hz]
  have h1 : (∫ r in x..y, Q r) / (y - x) < Q y := by
    rw [div_lt_iff₀ (sub_pos.2 hxy)]
    have hm : (x + y) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    have e := intervalIntegral.integral_add_adjacent_intervals (hint x hx _ hm) (hint _ hm y hy)
    have a1 := upper x hx _ hm (by linarith)
    have a2 := upper _ hm y hy (by linarith)
    have a3 := mul_lt_mul_of_pos_left (hQ hm hy (by linarith)) (show 0 < (x + y) / 2 - x by linarith)
    rw [← e]; linarith
  refine h1.trans_le ?_
  rw [le_div_iff₀ (sub_pos.2 hyz)]
  have := lower y hy z hz hyz.le
  linarith

lemma exists_factor [IsProbabilityMeasure μ] {u : X → ℝ} (hu : Measurable u) (hat : ∀ c, μ {x | u x = c} = 0) :
    ∃ (s : X → ℝ) (φ : ℝ → ℝ), MeasurePreserving s μ (volume.restrict (Ioo 0 1)) ∧
      StrictConvexOn ℝ (Ioo 0 1) φ ∧ ∀ᵐ x ∂μ, HasDerivAt φ (u x) (s x) := by
  let ν := μ.map u
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hu.aemeasurable
  have hν : ∀ c, ν {c} = 0 := fun c => by
    rw [Measure.map_apply hu (measurableSet_singleton c)]; exact hat c
  obtain ⟨-, hF, hivt⟩ := uniform ν hν
  have hs : MeasurePreserving (fun x => cdf ν (u x)) μ (volume.restrict (Ioo 0 1)) :=
    hF.comp ⟨hu, rfl⟩
  choose! Q hQ using hivt
  have hmono : StrictMonoOn Q (Ioo 0 1) := by
    intro a ha b hb hab
    by_contra hle
    have := (cdf ν).mono (not_lt.1 hle)
    rw [hQ a ha, hQ b hb] at this
    linarith
  refine ⟨_, _, hs, primitive_strict hmono, ?_⟩
  let D : Set ℝ := {t | t ∈ Ioo (0 : ℝ) 1 ∧ ¬ ContinuousWithinAt Q (Ioo 0 1) t} ∪
    {c | ∃ x y, x ∈ univ ∧ y ∈ univ ∧ x < y ∧ cdf ν x = c ∧ cdf ν y = c}
  have hD : D.Countable := hmono.monotoneOn.countable_not_continuousWithinAt.union
    ((cdf ν).mono.monotoneOn univ).countable_setOfPred_two_preimages
  have hgood : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 ∧ t ∉ D :=
    (ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae (hD.ae_notMem volume))
  rw [← hs.map_eq] at hgood
  filter_upwards [ae_of_ae_map hs.aemeasurable hgood] with x hx
  obtain ⟨hx1, hx2⟩ := hx
  have hux : Q (cdf ν (u x)) = u x := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hx2 (Or.inr ⟨_, _, trivial, trivial, h, hQ _ hx1, rfl⟩)
    · exact hx2 (Or.inr ⟨_, _, trivial, trivial, h, rfl, hQ _ hx1⟩)
  have hcont : ContinuousAt Q (cdf ν (u x)) := by
    have : ContinuousWithinAt Q (Ioo 0 1) (cdf ν (u x)) := by
      by_contra h; exact hx2 (Or.inl ⟨hx1, h⟩)
    exact this.continuousAt (isOpen_Ioo.mem_nhds hx1)
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hder := intervalIntegral.integral_hasDerivAt_right
    (hmono.monotoneOn.mono (OrdConnected.uIcc_subset ordConnected_Ioo hhalf hx1)).intervalIntegrable
    ⟨Ioo 0 1, isOpen_Ioo.mem_nhds hx1,
      (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hmono.monotoneOn).aestronglyMeasurable⟩ hcont
  rw [hux] at hder
  exact hder
end
end W30E

open MeasureTheory Set W30E in
theorem OMA.solution : type_of% @OMA.S_mo_219810_c2.main := by
  refine ⟨?_, ?_, fun X _ μ _ u hu hat => exists_factor hu hat⟩
  · intro X _ μ _ n Ω u s φ hΩ hs hφ hu
    exact no_atoms volume hΩ.measurableSet hs hφ (fun v => (InnerProductSpace.toDual ℝ _ v)) hu
  · intro X _ μ _ u s φ hs hφ hu
    refine ⟨fun h => ?_, strict_of_no_atoms hs hφ hu⟩
    exact (no_atoms volume measurableSet_Ioo hs h (fun v => ContinuousLinearMap.toSpanSingleton ℝ v)
      (hu.mono fun x hx => hx.hasFDerivAt)).1
