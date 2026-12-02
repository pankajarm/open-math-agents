import OMAStatements.S_mo_69590
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_69590.main := by
  refine ⟨MeasureTheory.Measure.dirac 0, inferInstance, ?_⟩
  rintro ⟨f, ν, hf, hν, hmap⟩
  have h1 : (MeasureTheory.Measure.dirac (0:ℝ)).map f
      = MeasureTheory.Measure.dirac (hf.mk f 0) := by
    rw [MeasureTheory.Measure.map_congr hf.ae_eq_mk,
      MeasureTheory.Measure.map_dirac' hf.measurable_mk]
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0:ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have h0 : ((MeasureTheory.volume : MeasureTheory.Measure ℝ).comap Subtype.val)
      {hf.mk f 0} = 0 := by
    rw [hemb.comap_apply]
    simp
  have h2 := hν h0
  rw [← hmap, h1] at h2
  simp at h2
