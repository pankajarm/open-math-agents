import OMAStatements.S_arxiv_2609_36133_c2
import Mathlib

namespace SL2609
open Set MeasureTheory Filter Topology OMA.S_arxiv_2609_36133_c2
open scoped ENNReal

/-- the coordinate along the strip -/
noncomputable def ht (u z : ℂ) : ℝ := (z * star u).im

lemma ht_cont (u : ℂ) : Continuous (ht u) := by unfold ht; fun_prop

lemma mul_star_one {u : ℂ} (hu : ‖u‖ = 1) : u * star u = 1 := by
  have := Complex.mul_conj u
  rw [Complex.normSq_eq_norm_sq, hu] at this
  simpa using this

/-- the line at height `s` -/
noncomputable def line (u : ℂ) (s x : ℝ) : ℂ := (x + s * Complex.I) * u

lemma line_iso {u : ℂ} (hu : ‖u‖ = 1) (s : ℝ) : Isometry (line u s) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, line, line]
  rw [show ((x : ℂ) + s * Complex.I) * u - (y + s * Complex.I) * u = ((x - y : ℝ) : ℂ) * u by
    push_cast; ring]
  rw [norm_mul, hu, mul_one, Complex.norm_real]

lemma eq_line {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) : line u (ht u z) (z * star u).re = z := by
  unfold line ht
  rw [Complex.re_add_im, mul_assoc, mul_comm (star u), mul_star_one hu, mul_one]

lemma section_le {u : ℂ} (hu : ‖u‖ = 1) (s a w : ℝ) :
    Measure.hausdorffMeasure 1 {z : ℂ | ht u z = s ∧ a ≤ (z * star u).re ∧ (z * star u).re ≤ a + w}
      ≤ ENNReal.ofReal w := by
  have hsub : {z : ℂ | ht u z = s ∧ a ≤ (z * star u).re ∧ (z * star u).re ≤ a + w} ⊆
      line u s '' Icc a (a + w) := by
    rintro z ⟨h1, h2, h3⟩
    exact ⟨_, ⟨h2, h3⟩, by rw [← h1]; exact eq_line hu z⟩
  refine (measure_mono hsub).trans ?_
  rw [(line_iso hu s).hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real,
    Real.volume_Icc]
  simp

lemma line_null {u : ℂ} (hu : ‖u‖ = 1) (s : ℝ) : volume {z : ℂ | ht u z = s} = 0 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  let L : ℂ →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ (LinearMap.mulRight ℝ (star u))
  have hL : ∀ z, L z = ht u z := fun z => rfl
  let A : AffineSubspace ℝ ℂ := (AffineSubspace.mk' (line u s 0) (LinearMap.ker L))
  have hls : ht u (line u s 0) = s := by
    unfold ht line
    rw [mul_assoc, mul_star_one hu]; simp
  have hA : {z : ℂ | ht u z = s} = (A : Set ℂ) := by
    ext z
    have e : L (z - line u s 0) = ht u z - s := by rw [map_sub, hL, hL, hls]
    simp only [A, SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, e,
      mem_ofPred_eq, sub_eq_zero]
  rw [hA]
  apply Measure.addHaar_affineSubspace
  intro htop
  have h1 : line u (s + 1) 0 ∈ A := by rw [htop]; trivial
  have h2 : line u (s + 1) 0 ∈ {z : ℂ | ht u z = s} := by rw [hA]; exact h1
  have h3 : ht u (line u (s + 1) 0) = s + 1 := by
    unfold ht line
    rw [mul_assoc, mul_star_one hu]; simp
  rw [mem_ofPred_eq, h3] at h2
  linarith

/-- For every `t` in `(0,1)` there is a quantile. -/
lemma quantile {G : Set ℂ} (hG : IsOpen G) (hv : volume G = 1) {u : ℂ} (hu : ‖u‖ = 1)
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∃ s : ℝ, volume (G ∩ {z | ht u z < s}) = ENNReal.ofReal t := by
  have hm : ∀ s, MeasurableSet {z | ht u z < s} := fun s =>
    (isOpen_lt (ht_cont u) continuous_const).measurableSet
  let μ : Measure ℝ := (volume.restrict G).map (ht u)
  have hmeas : Measurable (ht u) := (ht_cont u).measurable
  have hμ1 : IsProbabilityMeasure μ := by
    constructor
    rw [Measure.map_apply hmeas MeasurableSet.univ]
    simp [hv]
  have hna : ∀ s, μ {s} = 0 := by
    intro s
    rw [Measure.map_apply hmeas (measurableSet_singleton s)]
    exact measure_mono_null (fun z hz => hz) (Measure.absolutelyContinuous_of_le Measure.restrict_le_self
      (line_null hu s))
  let F : ℝ → ℝ := ProbabilityTheory.cdf μ
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro s
    have hmono : Monotone F := ProbabilityTheory.monotone_cdf μ
    rw [hmono.continuousAt_iff_leftLim_eq_rightLim]
    have hr := (ProbabilityTheory.cdf μ).rightLim_eq s
    have hsing := (ProbabilityTheory.cdf μ).measure_singleton s
    rw [ProbabilityTheory.measure_cdf, hna] at hsing
    have h3 : Function.leftLim F s ≤ F s := hmono.leftLim_le le_rfl
    have h4 := ENNReal.ofReal_eq_zero.1 hsing.symm
    have h5 : F s ≤ Function.leftLim F s := by linarith
    rw [show Function.rightLim F s = F s from hr]
    exact le_antisymm h3 h5
  obtain ⟨s, hs⟩ : ∃ s, F s = t :=
    mem_range_of_exists_le_of_exists_ge hFc
      ((ProbabilityTheory.tendsto_cdf_atBot μ).eventually (Iic_mem_nhds h0)).exists
      ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually (Ici_mem_nhds h1)).exists
  refine ⟨s, ?_⟩
  have h6 : μ (Iio s) = μ (Iic s) := by
    have : NullSingletonClass μ := ⟨hna⟩
    exact measure_congr Iio_ae_eq_Iic
  have h7 : ENNReal.ofReal (F s) = μ (Iic s) := by
    have := ProbabilityTheory.ofReal_cdf μ s
    exact this
  rw [← hs, h7, ← h6, Measure.map_apply hmeas measurableSet_Iio, Measure.restrict_apply
    (hmeas measurableSet_Iio), inter_comm]
  rfl

lemma value_le {G : Set ℂ} (hG : IsOpen G) (hv : volume G = 1) {w : ℝ} (hw : InStrip G w) :
    slicingValue G ≤ ENNReal.ofReal w := by
  classical
  obtain ⟨u, a, hu, hst⟩ := hw
  choose! q hq using fun (t : ℝ) (ht' : 0 < t ∧ t < 1) => quantile hG hv hu ht'.1 ht'.2
  let Ω : ℝ → Set ℂ := fun t => if t ≤ 0 then ∅ else if 1 ≤ t then G else G ∩ {z | ht u z < q t}
  have hΩ : ∀ t, 0 < t → t < 1 → Ω t = G ∩ {z | ht u z < q t} := by
    intro t h0 h1
    simp only [Ω]
    rw [if_neg (not_le.2 h0), if_neg (not_le.2 h1)]
  have hsl : Slicing G Ω := by
    constructor
    · rintro t ⟨h0, h1⟩
      rcases h0.eq_or_lt with rfl | h0
      · simp [Ω]
      rcases h1.eq_or_lt with rfl | h1
      · have e1 : Ω 1 = G := by simp [Ω]
        rw [e1]
        exact ⟨subset_rfl, hG.measurableSet, by rw [hv]; simp⟩
      rw [hΩ t h0 h1]
      exact ⟨inter_subset_left, hG.measurableSet.inter
        (isOpen_lt (ht_cont u) continuous_const).measurableSet, hq t ⟨h0, h1⟩⟩
    · rintro s ⟨h0, h1⟩ t ⟨h0', h1'⟩ hlt
      rcases h0.eq_or_lt with rfl | h0
      · simp [Ω]
      rcases h1'.eq_or_lt with rfl | h1'
      · rw [hΩ s h0 hlt]
        have : Ω 1 = G := by simp [Ω]
        rw [this]; exact inter_subset_left
      have h1s : s < 1 := by linarith
      have h0t : 0 < t := by linarith
      rw [hΩ s h0 h1s, hΩ t h0t h1']
      have hle : q s ≤ q t := by
        by_contra hcon
        have hm : volume (G ∩ {z | ht u z < q t}) ≤ volume (G ∩ {z | ht u z < q s}) :=
          measure_mono fun z hz => ⟨hz.1, lt_trans hz.2 (not_le.1 hcon)⟩
        rw [hq t ⟨h0t, h1'⟩, hq s ⟨h0, h1s⟩] at hm
        have := (ENNReal.ofReal_le_ofReal_iff h0.le).1 hm
        linarith
      exact fun z hz => ⟨hz.1, lt_of_lt_of_le hz.2 hle⟩
  have hfr : ∀ t ∈ Icc (0 : ℝ) 1,
      Measure.hausdorffMeasure 1 (G ∩ frontier (Ω t)) ≤ ENNReal.ofReal w := by
    rintro t ⟨h0, h1⟩
    rcases h0.eq_or_lt with rfl | h0
    · simp [Ω]
    rcases h1.eq_or_lt with rfl | h1
    · have : Ω 1 = G := by simp [Ω]
      rw [this, hG.inter_frontier_eq]; simp
    rw [hΩ t h0 h1]
    refine (measure_mono ?_).trans (section_le hu (q t) a w)
    rintro z ⟨hzG, hz⟩
    refine ⟨?_, hst z hzG⟩
    have hopen : IsOpen (G ∩ {z | ht u z < q t}) :=
      hG.inter (isOpen_lt (ht_cont u) continuous_const)
    rw [hopen.frontier_eq] at hz
    have hcl : z ∈ {z | ht u z ≤ q t} :=
      closure_minimal (fun y hy => (show ht u y < q t from hy.2).le)
        (isClosed_le (ht_cont u) continuous_const) hz.1
    by_contra hne
    exact hz.2 ⟨hzG, lt_of_le_of_ne hcl hne⟩
  have hle : slicingValue G ≤ cost G Ω := sInf_le ⟨Ω, hsl, rfl⟩
  refine hle.trans ?_
  calc cost G Ω ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal w :=
        setLIntegral_mono' measurableSet_Icc hfr
    _ = ENNReal.ofReal w := by simp

end SL2609

open SL2609 OMA.S_arxiv_2609_36133_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_36133_c2.main := by
  intro G hG hv
  refine ⟨fun w hw => value_le hG hv hw, value_le hG hv, fun w hlt hw => ?_⟩
  refine (value_le hG hv hw).trans_lt ((ENNReal.ofReal_lt_ofReal_iff ?_).2 hlt)
  unfold discCost
  have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  positivity
