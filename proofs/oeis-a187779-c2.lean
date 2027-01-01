import OMAStatements.S_oeis_a187779_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a187779_c2

set_option maxHeartbeats 1500000 in
private theorem firstGaps : firsts 211 = [1,2,4,6,8,14,10,12] := by
  decide +kernel

private theorem closingPositions :
    positions [1,2,4,6,8,14,10,12] = [0,1,2,3,4,7] := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a187779_c2.main := by
  refine ⟨firstGaps, ?_⟩
  rw [firstGaps]
  constructor
  · rw [closingPositions]
    rfl
  · unfold values
    rw [closingPositions]
    rfl
