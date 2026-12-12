import OMAStatements.S_mo_248389
import Mathlib
-- Credit: @pankajarm

open MeasureTheory
open scoped ENNReal

theorem OMA.aux_mo_248389_img (φ : ℝ → (ℕ → Bool)) (hφ : Measurable φ)
    (hinj : Function.Injective φ) (s : Set ℝ) (hs : MeasurableSet s) :
    MeasurableSet (φ '' s) :=
  hs.image_of_measurable_injOn hφ hinj.injOn

theorem OMA.aux_mo_248389_eq (F : MeasurableSpace ℝ) (hF : F ≤ borel ℝ)
    (hc : @MeasurableSpace.CountablyGenerated ℝ F) (hs : @MeasurableSingletonClass ℝ F) :
    F = borel ℝ := by
  refine le_antisymm hF ?_
  intro s hsm
  let φ : ℝ → (ℕ → Bool) := @MeasurableSpace.mapNatBool ℝ F hc
  have hφF : @Measurable ℝ (ℕ → Bool) F _ φ := @MeasurableSpace.measurable_mapNatBool ℝ F hc
  have hsep : @MeasurableSpace.SeparatesPoints ℝ F :=
    @MeasurableSpace.separatesPoints_of_measurableSingletonClass ℝ F hs
  have hinj : Function.Injective φ := @MeasurableSpace.injective_mapNatBool ℝ F hc hsep
  have hφ : @Measurable ℝ (ℕ → Bool) (borel ℝ) _ φ := hφF.mono hF le_rfl
  have himg := OMA.aux_mo_248389_img φ hφ hinj s hsm
  have := hφF himg
  rwa [hinj.preimage_image] at this

theorem OMA.aux_mo_248389_int (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hint : (∫⁻ x, f x ∂volume) = 1) :
    (Integrable (fun x ↦ -Real.log (f x).toReal) (volume.withDensity f) ↔
        Integrable (fun x ↦ (f x).toReal * Real.log (f x).toReal) volume) := by
  have hlt : ∀ᵐ x ∂(volume : Measure ℝ), f x < ∞ :=
    ae_lt_top hf (by rw [hint]; exact ENNReal.one_ne_top)
  rw [integrable_withDensity_iff hf hlt]
  have : (fun x => -Real.log (f x).toReal * (f x).toReal) =
      -(fun x => (f x).toReal * Real.log (f x).toReal) := by
    funext x; simp only [Pi.neg_apply]; ring
  rw [this, integrable_neg_iff]

theorem OMA.solution : type_of% @OMA.S_mo_248389.main := by
  intro F G hF hG hcF hcG hsF hsG f hf hint
  have e1 := OMA.aux_mo_248389_eq F hF hcF hsF
  have e2 := OMA.aux_mo_248389_eq G hG hcG hsG
  subst e1 e2
  exact ⟨rfl, rfl, OMA.aux_mo_248389_int f hf hint⟩
