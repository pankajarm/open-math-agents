import OMAStatements.S_arxiv_2006_11170
import Mathlib

open ProbabilityTheory MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11170.main := by
  intro δ hδ μ η hη
  have h := mgf_gaussianReal (p := gaussianReal μ 1) (X := fun x => x - μ) (μ := 0) (v := 1)
    (by rw [gaussianReal_map_sub_const]; simp) η
  simp only [mgf] at h
  rw [h]
  simp
