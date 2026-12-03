import OMAStatements.S_mo_434652
import Mathlib

open MeasureTheory ProbabilityTheory unitInterval in
theorem OMA.solution : type_of% @OMA.S_mo_434652.main := by
  intro Y _ _ _ K _
  obtain ⟨g, hg, hmap⟩ := MeasureTheory.Measure.exists_measurable_map_eq (K ∘ₘ (volume : Measure I))
  refine ⟨g, hg, fun e he hb => ?_⟩
  obtain ⟨C, hC⟩ := hb
  have hint : Integrable e (K ∘ₘ (volume : Measure I)) :=
    Integrable.of_bound he.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  rw [← integral_map hg.aemeasurable he.aestronglyMeasurable, hmap]
  rw [Measure.comp_eq_comp_const_apply] at hint ⊢
  rw [Kernel.integral_comp hint]
  simp
