import OMAStatements.S_mo_415555
import Mathlib

open MeasureTheory TopologicalSpace in
theorem OMA.solution : type_of% @OMA.S_mo_415555.main := by
  intro E _ _ _
  constructor
  · rintro ⟨m, hm⟩
    have h := (hm E m (Measure.dirac 0) inferInstance id).2 measurable_id
    have hs := h.isSeparable_range
    rw [Set.range_id] at hs
    exact isSeparable_univ_iff.1 hs
  · intro hsep
    have : SecondCountableTopology E := inferInstance
    refine ⟨borel E, fun Ω mΩ P _ X => ?_⟩
    let _ : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    exact stronglyMeasurable_iff_measurable
