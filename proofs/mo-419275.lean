import OMAStatements.S_mo_419275
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_419275.main := by
  intro Ω _ P _ F W hB _ _
  refine ⟨fun t => stronglyMeasurable_const, fun t ω => rfl, ?_⟩
  intro hW
  have h1 := hW 1
  have hbot : (Filtration.natural (m := inferInstance) (OMA.S_mo_419275.zeroProcess Ω)
      (fun _ => stronglyMeasurable_const)) 1 = ⊥ := by
    apply le_antisymm _ bot_le
    refine iSup₂_le fun j _ => ?_
    exact (MeasurableSpace.comap_const (0:ℝ)).le
  rw [hbot] at h1
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  obtain ⟨c, hc⟩ := stronglyMeasurable_bot_iff.mp h1
  have hlaw := (hB.hasLaw_eval 1).map_eq
  rw [hc, Measure.map_const, measure_univ, one_smul] at hlaw
  have hns := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h0 : gaussianReal 0 1 {c} = 0 := measure_singleton c
  rw [← hlaw] at h0
  simp at h0
