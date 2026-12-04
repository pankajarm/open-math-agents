import OMAStatements.S_arxiv_2108_05420
import Mathlib

open OMA.S_arxiv_2108_05420 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_05420.main := by
  intro E k hk
  refine ⟨?_, ?_, ?_⟩
  · simp only [stepError, Finset.sum_range_sub]; ring
  · have : E k - E 0 = ∑ i ∈ Finset.range k, stepError E i := by
      simp only [stepError, Finset.sum_range_sub]
    rw [this]; exact Finset.abs_sum_le_sum_abs _ _
  · have h : ∀ i ∈ Finset.range k, |stepError E i| ≤ maxStepError E k hk := by
      intro i hi
      unfold maxStepError
      apply Finset.le_max'
      exact Finset.mem_image_of_mem _ hi
    calc (∑ i ∈ Finset.range k, |stepError E i|) ≤ ∑ i ∈ Finset.range k, maxStepError E k hk :=
          Finset.sum_le_sum h
      _ = (k : ℝ) * maxStepError E k hk := by simp

