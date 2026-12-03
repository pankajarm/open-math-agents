import OMAStatements.S_mo_416163
import Mathlib

open OMA.S_mo_416163 in
theorem OMA.solution : type_of% @OMA.S_mo_416163.main := by
  refine ⟨fun g a hg => ?_, ?_⟩
  · rw [Matrix.det_fin_two] at hg
    refine ⟨?_, ?_, ?_⟩
    · simp only [hyper, act1, Fin.sum_univ_two]
      linear_combination (norm := skip) (g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) * hyper a * hg
      simp only [hyper]; ring
    · simp only [hyper, act2, Fin.sum_univ_two]
      linear_combination (norm := skip) (g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) * hyper a * hg
      simp only [hyper]; ring
    · simp only [hyper, act3, Fin.sum_univ_two]
      linear_combination (norm := skip) (g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) * hyper a * hg
      simp only [hyper]; ring
  · refine ⟨fun _ _ _ => 0, fun i j k => if i = 0 ∧ j = 0 ∧ k = 0 then 1 else if i = 1 ∧ j = 1 ∧ k = 1 then 1 else 0, ?_⟩
    simp [hyper]
