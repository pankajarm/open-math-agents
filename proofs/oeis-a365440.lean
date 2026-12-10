import OMAStatements.S_oeis_a365440
import Mathlib

open OMA.S_oeis_a365440 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a365440.main) := by
  intro h
  have s25 : Nat.sqrt (8 * 3 + 1) = 5 := Nat.sqrt_eq' 5
  have s17 : Nat.sqrt (8 * (3 - 1) + 1) = 4 := by
    exact (Nat.eq_sqrt.2 (by norm_num)).symm
  have hr3 : halfRuns 3 = [2, 1] := by
    unfold halfRuns; rw [s25]; decide
  have hr2 : halfRuns (3 - 1) = [2] := by
    unfold halfRuns; rw [s17]; decide
  have hl : layer 3 = {(0, 2), (1, 2), (2, 0), (2, 1)} := by
    unfold layer area; rw [hr3, hr2]; decide
  have hc : inColumn 3 1 := by
    refine ⟨{(0, 2), (1, 2)}, {(2, 0), (2, 1)}, ?_, by decide, by decide⟩
    unfold twoParts connected separated widthOne
    rw [hl]; decide
  have := (h.1 1 3 Nat.one_pos (by norm_num)).1 hc 0
  revert this
  unfold difference; rw [hr3, hr2]; decide
