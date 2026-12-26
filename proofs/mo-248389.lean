import OMAStatements.S_mo_248389
import Mathlib

open MeasureTheory
open scoped ENNReal

namespace OMA_H_S

theorem key {β : Type} [MeasurableSpace β] [MeasurableSpace.CountablySeparated β]
    (g : ℝ → β) (hg : @Measurable ℝ β (borel ℝ) _ g) (hi : Function.Injective g) :
    @MeasurableEmbedding ℝ β (borel ℝ) _ g := by
  letI : MeasurableSpace ℝ := borel ℝ
  haveI : BorelSpace ℝ := ⟨rfl⟩
  exact hg.measurableEmbedding hi

theorem ent (f : ℝ → ℝ≥0∞) (hf : Measurable f) (h1 : (∫⁻ x, f x ∂volume) = 1) :
    Integrable (fun x ↦ -Real.log (f x).toReal) (volume.withDensity f) ↔
        Integrable (fun x ↦ (f x).toReal * Real.log (f x).toReal) volume := by
  have hlt : ∀ᵐ x ∂volume, f x < ∞ := ae_lt_top hf (by rw [h1]; exact ENNReal.one_ne_top)
  rw [integrable_withDensity_iff hf hlt]
  rw [← integrable_neg_iff]
  apply integrable_congr
  filter_upwards with x
  simp [mul_comm]

theorem eqb (F : MeasurableSpace ℝ) (h : F ≤ borel ℝ)
    (cF : @MeasurableSpace.CountablyGenerated ℝ F)
    (sF : @MeasurableSingletonClass ℝ F) : F = borel ℝ := by
  refine le_antisymm h ?_
  intro s hs'
  have hm : @Measurable ℝ ℝ (borel ℝ) F id := fun t ht => h t ht
  have he : @MeasurableEmbedding ℝ ℝ (borel ℝ) F id := by
    letI := F
    haveI := cF
    haveI := sF
    haveI : MeasurableSpace.CountablySeparated ℝ := inferInstance
    exact key id hm Function.injective_id
  have := he.measurableSet_image.2 hs'
  simpa using this

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_248389.main := by
  intro F G hF hG cF cG sF sG f hf h1
  refine ⟨OMA_H_S.eqb F hF cF sF, OMA_H_S.eqb G hG cG sG, ?_⟩
  clear sF sG cF cG hF hG
  clear F G
  exact OMA_H_S.ent f hf h1
