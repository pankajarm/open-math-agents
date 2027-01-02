import OMAStatements.S_mo_334436_c2
import Mathlib

namespace K334436
open OMA.S_mo_334436_c2 MeasureTheory ENNReal Set

lemma div_infinite (σ : ℝ) (hσ : 0 ≤ σ) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-1 - σ)) = ∞ := by
  by_contra h
  have hi : IntegrableOn (fun t : ℝ => t ^ (-1 - σ)) (Ioo 0 1) := by
    refine ⟨(measurable_id.pow_const _).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    refine lt_of_le_of_lt (le_of_eq ?_) (lt_top_iff_ne_top.2 h)
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [Real.enorm_eq_ofReal (Real.rpow_nonneg ht.1.le _)]
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).1 hi
  linarith

variable {X Y : Type} [MetricSpace X] [MeasurableSpace X] [MetricSpace Y]

lemma inner_mono (μ : Measure X) (f : X → Y) (Q : Set X) (p α : ℝ) (hα : 0 < α) {t : ℝ} (ht : t ≤ 1) :
    innerE μ f Q p α 1 ≤ innerE μ f Q p α t := by
  unfold innerE
  refine lintegral_mono fun y => lintegral_mono fun x => ?_
  exact ENNReal.div_le_div_left (ENNReal.rpow_le_rpow (measure_mono (Metric.ball_subset_ball ht)) hα.le) _

lemma inner_zero (μ : Measure X) (f : X → Y) (Q : Set X) (p q s α : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hs : 0 ≤ s) (hα : 0 < α) (hE : energy μ f Q p q s α ≠ ∞) : innerE μ f Q p α 1 = 0 := by
  by_contra h0
  have hr : innerE μ f Q p α 1 ^ (p / q) ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]; push Not
    exact ⟨fun h => absurd h h0, fun _ => by positivity⟩
  apply hE
  unfold energy
  have : ∫⁻ t in Ioi (0 : ℝ), innerE μ f Q p α t ^ (p / q) * ENNReal.ofReal (t ^ (-1 - s * q)) = ∞ := by
    refine top_unique ?_
    calc (∞ : ℝ≥0∞) = innerE μ f Q p α 1 ^ (p / q) * ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-1 - s * q)) := by
          rw [div_infinite _ (by positivity), ENNReal.mul_top hr]
      _ = ∫⁻ t in Ioo (0 : ℝ) 1, innerE μ f Q p α 1 ^ (p / q) * ENNReal.ofReal (t ^ (-1 - s * q)) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_)]
          intro htop
          have := hE
          unfold energy at this
          apply this
          have h2 : ∫⁻ t in Ioi (0 : ℝ), innerE μ f Q p α t ^ (p / q) * ENNReal.ofReal (t ^ (-1 - s * q)) = ∞ := by
            refine top_unique ?_
            calc (∞ : ℝ≥0∞) = ∫⁻ t in Ioo (0 : ℝ) (1 / 2), ∞ := by
                  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo,
                    ENNReal.top_mul (by norm_num)]
              _ ≤ ∫⁻ t in Ioo (0 : ℝ) (1 / 2), innerE μ f Q p α t ^ (p / q) * ENNReal.ofReal (t ^ (-1 - s * q)) := by
                  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
                  have h3 : innerE μ f Q p α t = ∞ := top_unique (htop ▸ inner_mono μ f Q p α hα (by linarith [ht.2]))
                  rw [h3, ENNReal.top_rpow_of_pos (by positivity), ENNReal.top_mul]
                  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
                  exact Real.rpow_pos_of_pos ht.1 _
              _ ≤ _ := lintegral_mono_set (Ioo_subset_Ioi_self)
          rw [h2, ENNReal.top_rpow_of_pos hq]
      _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, innerE μ f Q p α t ^ (p / q) * ENNReal.ofReal (t ^ (-1 - s * q)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
          gcongr
          exact inner_mono μ f Q p α hα ht.2.le
      _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self
  rw [this, ENNReal.top_rpow_of_pos hq]

lemma part1 [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] (μ : Measure X) [SFinite μ]
    (f : X → Y) (Q : Set X) (p q s α : ℝ) (C : ℝ≥0∞)
    (hp : 0 < p) (hq : 0 < q) (hs : 0 ≤ s) (hα : 0 < α) (hC : C ≠ ∞) (hf : Measurable f) (hQ : MeasurableSet Q)
    (hb : ∀ x ∈ Q, μ (Metric.ball x 1) ≤ C) (hE : energy μ f Q p q s α ≠ ∞) :
    ∀ᵐ y ∂μ.restrict Q, ∀ᵐ x ∂μ.restrict Q, f x = f y := by
  have h0 := inner_zero μ f Q p q s α hp hq hs hα hE
  set C' := max C 1 with hC'
  have hC'1 : C' ≠ ∞ := max_ne_top hC (by simp)
  have hC'0 : C' ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hk : (C' ^ α)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by
    rw [Ne, ENNReal.rpow_eq_zero_iff]; push Not
    exact ⟨fun h => absurd h hC'0, fun _ => hα.le⟩)
  have hk0 : (C' ^ α)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.rpow_ne_top_of_nonneg hα.le hC'1)
  let a : X → X → ℝ≥0∞ := fun y x => ENNReal.ofReal (dist (f x) (f y) ^ p)
  have ha : Measurable (Function.uncurry a) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ _)
    exact (hf.comp measurable_snd).dist (hf.comp measurable_fst)
  have hle : ∫⁻ y in Q, ∫⁻ x in Q, a y x * (C' ^ α)⁻¹ ∂μ ∂μ ≤ innerE μ f Q p α 1 := by
    unfold innerE
    refine lintegral_mono fun y => setLIntegral_mono' hQ fun x hx => ?_
    rw [← div_eq_mul_inv]
    exact ENNReal.div_le_div_left (ENNReal.rpow_le_rpow ((hb x hx).trans (le_max_left _ _)) hα.le) _
  rw [h0, nonpos_iff_eq_zero] at hle
  simp only [lintegral_mul_const' _ _ hk] at hle
  rw [mul_eq_zero, or_iff_left hk0] at hle
  have hm : Measurable fun y => ∫⁻ x in Q, a y x ∂μ := ha.lintegral_prod_right'
  rw [lintegral_eq_zero_iff hm] at hle
  filter_upwards [hle] with y hy
  rw [Pi.zero_apply, lintegral_eq_zero_iff (ha.of_uncurry_left)] at hy
  filter_upwards [hy] with x hx
  have : dist (f x) (f y) ^ p = 0 := by
    have h1 : ENNReal.ofReal (dist (f x) (f y) ^ p) = 0 := hx
    rw [ENNReal.ofReal_eq_zero] at h1
    exact le_antisymm h1 (Real.rpow_nonneg dist_nonneg _)
  rw [Real.rpow_eq_zero dist_nonneg hp.ne'] at this
  exact dist_eq_zero.1 this

end K334436

open K334436 in
theorem OMA.solution : type_of% @OMA.S_mo_334436_c2.main := by
  refine ⟨fun X Y _ _ _ _ _ _ μ _ f Q p q s α C hp hq hs hα hC hf hQ hb hE =>
    part1 μ f Q p q s α C hp hq hs hα hC hf hQ hb hE, ?_, ?_⟩
  · intro X Y _ _ _ _ _ _ _ μ _ _ f p q s α C hp hq hs hα hC hf hb hE x y
    have h := part1 μ f Set.univ p q s α C hp hq hs hα hC hf.measurable MeasurableSet.univ (fun x _ => hb x) hE
    rw [MeasureTheory.Measure.restrict_univ] at h
    haveI : Nonempty X := ⟨x⟩
    haveI : (MeasureTheory.ae μ).NeBot := MeasureTheory.ae_neBot.2 (fun h0 => by
      have := (isOpen_univ.measure_eq_zero_iff μ).1 (by rw [h0]; rfl)
      exact Set.univ_nonempty.ne_empty this)
    obtain ⟨y0, hy0⟩ := h.exists
    have hopen : IsOpen {x | f x ≠ f y0} := isOpen_ne_fun hf continuous_const
    have hnull : μ {x | f x ≠ f y0} = 0 := by
      rw [← MeasureTheory.ae_iff]; exact hy0
    have hemp := (hopen.measure_eq_zero_iff μ).1 hnull
    have e : ∀ z, f z = f y0 := fun z => by
      by_contra hz
      have : z ∈ {x | f x ≠ f y0} := hz
      rw [hemp] at this; exact this
    rw [e x, e y]
  · intro X Y _ _ _ μ Q c p q s α hp hq
    unfold OMA.S_mo_334436_c2.energy OMA.S_mo_334436_c2.innerE
    simp only [dist_self, Real.zero_rpow hp.ne', ENNReal.ofReal_zero, ENNReal.zero_div, MeasureTheory.lintegral_zero,
      ENNReal.zero_rpow_of_pos (div_pos hp hq), zero_mul, ENNReal.zero_rpow_of_pos hq]
