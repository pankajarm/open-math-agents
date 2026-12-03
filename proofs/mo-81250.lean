import OMAStatements.S_mo_81250
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_81250.main := by
  intro n a w hw
  refine ⟨fun i => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, ?_⟩
  intro f hf
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  obtain ⟨h0, h1⟩ := hf i
  rcases le_total (a i) 0 with h | h
  · have : min 1 (max 0 (a i)) = 0 := by
      rw [max_eq_left h]; simp
    rw [this]; nlinarith
  · rcases le_total (a i) 1 with h' | h'
    · have : min 1 (max 0 (a i)) = a i := by
        rw [max_eq_right h, min_eq_right h']
      rw [this]; nlinarith
    · have : min 1 (max 0 (a i)) = 1 := by
        rw [max_eq_right h]; exact min_eq_left h'
      rw [this]; nlinarith
