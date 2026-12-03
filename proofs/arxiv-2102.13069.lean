import OMAStatements.S_arxiv_2102_13069
import Mathlib

namespace OMA.W220

open OMA.S_arxiv_2102_13069 in
theorem pc_eq {m n : ℕ} (κ : ℝ) (A : SignMatrix m n → Prop) [DecidablePred A] :
    (pairCount κ A : ℝ) = ∑ G, if A G then (partitionCount κ G : ℝ) else 0 := by
  classical
  unfold pairCount partitionCount
  rw [Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun G _ => ?_)
  rw [Finset.card_filter]
  by_cases h : A G
  · simp [h]
  · simp [h]

end OMA.W220

open OMA.S_arxiv_2102_13069 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_13069.main := by
  intro m n κ A _ _ _ _
  have h1 := OMA.W220.pc_eq κ A
  have h2 := OMA.W220.pc_eq κ (fun _ : SignMatrix m n => True)
  simp only [if_true] at h2
  rw [h1, h2]
  unfold uniformMean
  have hN : (Fintype.card (SignMatrix m n) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [div_div_div_cancel_right₀ hN]
