import OMAStatements.S_oeis_a113571
import Mathlib
open OMA.S_oeis_a113571 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a113571.main) := by
  intro h
  have hm : (86021 : ℕ) ∈ firstAt 12 := by
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · left; decide
    · unfold dividesPart; decide
  have := (h 11).2 hm
  simp [proposed] at this
