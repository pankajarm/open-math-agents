import OMAStatements.S_mo_469167
import Mathlib

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_469167.main := by
  constructor
  · have h : ∀ S ∈ (Finset.univ : Finset (Finset (ZMod 3 × ZMod 3))),
        (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → x + y + z ≠ 0) → S.card ≤ 4 := by
      decide +kernel
    intro S hS
    exact h S (Finset.mem_univ _) hS
  · decide +kernel
