import OMAStatements.S_mo_266771
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_266771.main := by
  intro Y t hY hA hB
  have h1 := MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos volume (Y ∩ Set.Iio t)
    (hY.inter measurableSet_Iio) hA
  have h2 := MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos volume (Y ∩ Set.Ioi t)
    (hY.inter measurableSet_Ioi) hB
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem h1 h2)
  have hd : ε / 2 ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  obtain ⟨hdA, hdB⟩ := hsub hd
  obtain ⟨a, ⟨haY, hat⟩, b, ⟨hbY, hbt⟩, hab⟩ := hdA
  obtain ⟨c, ⟨hcY, hct⟩, e, ⟨heY, het⟩, hce⟩ := hdB
  simp only [Set.mem_Iio, Set.mem_Ioi] at hat hbt hct het
  exact ⟨b, hbY, a, haY, e, heY, c, hcY, by linarith, by linarith, by linarith, by linarith⟩

