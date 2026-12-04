import OMAStatements.S_mo_297474
import Mathlib

namespace W267_297474

open MeasureTheory Set

theorem ms_eq (μ : Measure ℝ) (g : ℝ → ℝ) (hg : AEMeasurable g μ) (h0 : ∀ x, 0 ≤ g x) :
    OMA.S_mo_297474.momentSeries μ g = ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ := by
  unfold OMA.S_mo_297474.momentSeries
  rw [← lintegral_tsum (fun k => ((hg.pow_const k).div_const _).ennreal_ofReal)]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by have := h0 x; positivity)
    (Real.summable_pow_div_factorial _)]
  congr 1
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

theorem I_max (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ → ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (max 0 (h x))) ∂μ < ⊤ ↔
      ∫⁻ x, ENNReal.ofReal (Real.exp (h x)) ∂μ < ⊤ := by
  constructor
  · intro H
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) H
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_max_right _ _))
  · intro H
    have hle : ∀ x, ENNReal.ofReal (Real.exp (max 0 (h x))) ≤
        1 + ENNReal.ofReal (Real.exp (h x)) := by
      intro x
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      rcases le_total 0 (h x) with hx | hx
      · rw [max_eq_right hx]; linarith
      · rw [max_eq_left hx, Real.exp_zero]; linarith [Real.exp_pos (h x)]
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    rw [lintegral_add_left measurable_const]
    simp only [lintegral_const, one_mul]
    exact ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, H⟩

theorem memLp_iff (μ : Measure ℝ) (f : ℝ → ℝ) (hf : AEMeasurable f μ) (p m : ℝ) (hp : 0 < p)
    (hm : 0 < m) :
    MemLp (fun x => m ^ f x) (ENNReal.ofReal p) μ ↔
      ∫⁻ x, ENNReal.ofReal (Real.exp (p * Real.log m * f x)) ∂μ < ⊤ := by
  have hmeas : AEStronglyMeasurable (fun x => m ^ f x) μ := (hf.const_pow m).aestronglyMeasurable
  have hint : ∀ x, ‖m ^ f x‖ₑ ^ (ENNReal.ofReal p).toReal =
      ENNReal.ofReal (Real.exp (p * Real.log m * f x)) := by
    intro x
    rw [ENNReal.toReal_ofReal hp.le, Real.enorm_eq_ofReal (Real.rpow_nonneg hm.le _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hm.le _) hp.le, ← Real.rpow_mul hm.le,
      Real.rpow_def_of_pos hm]
    congr 2
    ring
  constructor
  · intro h
    have := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using hp)
      ENNReal.ofReal_ne_top).1 h.2
    simpa only [hint] using this
  · intro h
    refine ⟨hmeas, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using hp)
      ENNReal.ofReal_ne_top).2 ?_⟩
    simpa only [hint] using h

theorem ae_bound (μ : Measure ℝ) (g : ℝ → ℝ) (hg : MemLp g ⊤ μ) :
    ∃ K : ℝ, ∀ᵐ x ∂μ, ‖g x‖ ≤ K := by
  have h2 := hg.2
  rw [eLpNorm_exponent_top] at h2
  refine ⟨(eLpNormEssSup g μ).toReal, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
  rw [← ofReal_norm] at hx
  exact (ENNReal.ofReal_le_iff_le_toReal h2.ne).1 hx

theorem top_iff (μ : Measure ℝ) (f : ℝ → ℝ) (hf : AEMeasurable f μ) (m : ℝ) (hm : 0 < m) :
    MemLp (fun x => m ^ f x) ⊤ μ ↔ ∃ C : ℝ, ∀ᵐ x ∂μ, Real.log m * f x ≤ C := by
  constructor
  · intro h
    obtain ⟨K, hK⟩ := ae_bound μ _ h
    refine ⟨K, ?_⟩
    filter_upwards [hK] with x hx
    rw [Real.norm_eq_abs, Real.rpow_def_of_pos hm, abs_of_pos (Real.exp_pos _)] at hx
    linarith [Real.add_one_le_exp (Real.log m * f x)]
  · rintro ⟨C, hC⟩
    refine memLp_top_of_bound (hf.const_pow m).aestronglyMeasurable (Real.exp C) ?_
    filter_upwards [hC] with x hx
    rw [Real.norm_eq_abs, Real.rpow_def_of_pos hm, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 hx

end W267_297474

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_297474.main := by
  intro a b f μ hf
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  refine ⟨fun p hp => ⟨fun m hm => ?_, ?_⟩, fun m hm => W267_297474.top_iff μ f hf m hm, ?_⟩
  · rw [W267_297474.memLp_iff μ f hf p m hp hm, W267_297474.ms_eq μ _
      (aemeasurable_const.max (hf.const_mul _)) (fun x => le_max_left _ _), W267_297474.I_max]
  · have hms : ∀ c : ℝ, 0 < c → OMA.S_mo_297474.momentSeries μ (fun x => c * |f x|) =
        ∫⁻ x, ENNReal.ofReal (Real.exp (c * |f x|)) ∂μ := fun c hc =>
      W267_297474.ms_eq μ _ (hf.abs.const_mul c) (fun x => by positivity)
    constructor
    · intro H c hc
      rw [hms c hc]
      have h1 := (W267_297474.memLp_iff μ f hf p _ hp (Real.exp_pos (c / p))).1
        (H _ (Real.exp_pos _))
      have h2 := (W267_297474.memLp_iff μ f hf p _ hp (Real.exp_pos (-c / p))).1
        (H _ (Real.exp_pos _))
      simp only [Real.log_exp] at h1 h2
      have e1 : ∀ x, p * (c / p) * f x = c * f x := fun x => by field_simp
      have e2 : ∀ x, p * (-c / p) * f x = -(c * f x) := fun x => by field_simp
      simp only [e1, e2] at h1 h2
      have hle : ∀ x, ENNReal.ofReal (Real.exp (c * |f x|)) ≤
          ENNReal.ofReal (Real.exp (c * f x)) + ENNReal.ofReal (Real.exp (-(c * f x))) := by
        intro x
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        apply ENNReal.ofReal_le_ofReal
        rcases abs_cases (f x) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; linarith [Real.exp_pos (-(c * f x))]
        · rw [h, mul_neg]; linarith [Real.exp_pos (c * f x)]
      refine lt_of_le_of_lt (lintegral_mono hle) ?_
      have hme : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (c * f x))) μ :=
        (Real.measurable_exp.comp_aemeasurable (hf.const_mul c)).ennreal_ofReal
      rw [lintegral_add_left' hme]
      exact ENNReal.add_lt_top.2 ⟨h1, h2⟩
    · intro H m hm
      rw [W267_297474.memLp_iff μ f hf p m hp hm]
      have hc : 0 < |p * Real.log m| + 1 := by positivity
      have h1 := H _ hc
      rw [hms _ hc] at h1
      refine lt_of_le_of_lt (lintegral_mono fun x => ?_) h1
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.2
      have := le_abs_self (p * Real.log m * f x)
      rw [abs_mul] at this
      nlinarith [abs_nonneg (f x), abs_nonneg (p * Real.log m)]
  · constructor
    · intro H
      obtain ⟨C1, h1⟩ := (W267_297474.top_iff μ f hf _ (Real.exp_pos 1)).1 (H _ (Real.exp_pos 1))
      obtain ⟨C2, h2⟩ := (W267_297474.top_iff μ f hf _ (Real.exp_pos (-1))).1
        (H _ (Real.exp_pos (-1)))
      refine memLp_top_of_bound hf.aestronglyMeasurable (max C1 C2) ?_
      filter_upwards [h1, h2] with x hx1 hx2
      simp only [Real.log_exp] at hx1 hx2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [le_max_left C1 C2, le_max_right C1 C2]
    · intro H m hm
      obtain ⟨K, hK⟩ := W267_297474.ae_bound μ f H
      refine (W267_297474.top_iff μ f hf m hm).2 ⟨|Real.log m| * K, ?_⟩
      filter_upwards [hK] with x hx
      rw [Real.norm_eq_abs] at hx
      have := le_abs_self (Real.log m * f x)
      rw [abs_mul] at this
      nlinarith [abs_nonneg (Real.log m), abs_nonneg (f x)]
