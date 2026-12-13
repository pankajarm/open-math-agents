import OMAStatements.S_mo_320675
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem OMA.part1_320675 {k : ℕ} (U : Set (Fin k → ℝ)) (p : (Fin k → ℝ) → (Fin k → ℝ))
    (Dp : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ))
    (hinj : Set.InjOn p U) (hd : ∀ z ∈ U, HasFDerivAt p (Dp z) z)
    (hdet : ∀ z ∈ U, (Dp z).det ≠ 0) (A : Set (Fin k → ℝ)) (hA : MeasurableSet A)
    (hAU : A ⊆ U) :
    (∀ z ∈ A, 0 < |(Dp z).det|) ∧
      volume (p '' A) = ∫⁻ z in A, ENNReal.ofReal |(Dp z).det| ∧
      (volume (p '' A) = 0 ↔ volume A = 0) := by
  have hpos : ∀ z ∈ A, 0 < |(Dp z).det| := fun z hz => abs_pos.2 (hdet z (hAU hz))
  have hd' : ∀ z ∈ A, HasFDerivWithinAt p (Dp z) A z :=
    fun z hz => (hd z (hAU hz)).hasFDerivWithinAt
  have heq : volume (p '' A) = ∫⁻ z in A, ENNReal.ofReal |(Dp z).det| :=
    (lintegral_abs_det_fderiv_eq_addHaar_image volume hA hd' (hinj.mono hAU)).symm
  refine ⟨hpos, heq, ?_, ?_⟩
  · intro h0
    rw [heq, lintegral_eq_zero_iff' (aemeasurable_ofReal_abs_det_fderivWithin volume hA hd')] at h0
    have h2 : ∀ᵐ z ∂(volume.restrict A), False := by
      filter_upwards [h0, ae_restrict_mem hA] with z hz hzA
      have := hpos z hzA
      simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hz
      linarith
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h2
    exact h2
  · intro h0
    rw [heq, Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]

theorem OMA.part2_320675 {k l : ℕ} (U : Set ((Fin k → ℝ) × (Fin l → ℝ)))
    (φ : (Fin k → ℝ) × (Fin l → ℝ) → (Fin k → ℝ) × (Fin l → ℝ))
    (Dφ : (Fin k → ℝ) × (Fin l → ℝ) →
      ((Fin k → ℝ) × (Fin l → ℝ)) →L[ℝ] ((Fin k → ℝ) × (Fin l → ℝ)))
    (hinj : Set.InjOn φ U) (hd : ∀ z ∈ U, HasFDerivAt φ (Dφ z) z)
    (hdet : ∀ z ∈ U, (Dφ z).det ≠ 0) (E : Set ((Fin k → ℝ) × (Fin l → ℝ)))
    (hE : MeasurableSet E) (hEU : E ⊆ U) :
    (∀ z ∈ E, 0 < |(Dφ z).det|) ∧
      volume (φ '' E) =
        ∫⁻ x : Fin k → ℝ, ∫⁻ y : Fin l → ℝ,
          E.indicator (fun z => ENNReal.ofReal |(Dφ z).det|) (x, y) := by
  have hd' : ∀ z ∈ E, HasFDerivWithinAt φ (Dφ z) E z :=
    fun z hz => (hd z (hEU hz)).hasFDerivWithinAt
  refine ⟨fun z hz => abs_pos.2 (hdet z (hEU hz)), ?_⟩
  have : (volume : Measure ((Fin k → ℝ) × (Fin l → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hE hd' (hinj.mono hEU),
    ← lintegral_indicator hE, Measure.volume_eq_prod]
  have hm : AEMeasurable (E.indicator (fun z => ENNReal.ofReal |(Dφ z).det|))
      ((volume : Measure (Fin k → ℝ)).prod (volume : Measure (Fin l → ℝ))) := by
    rw [aemeasurable_indicator_iff hE, ← Measure.volume_eq_prod]
    exact aemeasurable_ofReal_abs_det_fderivWithin volume hE hd'
  exact lintegral_prod _ hm

theorem OMA.solution : type_of% @OMA.S_mo_320675.main :=
  ⟨fun U p Dp h1 h2 h3 A hA hAU => OMA.part1_320675 U p Dp h1 h2 h3 A hA hAU,
    fun U φ Dφ h1 h2 h3 E hE hEU => OMA.part2_320675 U φ Dφ h1 h2 h3 E hE hEU⟩
