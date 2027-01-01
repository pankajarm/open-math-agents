import OMAStatements.S_oeis_a191398_c2
import Mathlib.Init

open OMA.S_oeis_a191398_c2

open History

private theorem flat (n : Nat) (r : History) : 0 < ways n 0 r := by
  induction n generalizing r with
  | zero => exact Nat.zero_lt_succ 0
  | succ n ih =>
    rw [ways, if_pos rfl]
    exact Nat.add_pos_left (ih _) _

private theorem first (n : Nat) :
    a (n+1) = a n + ways n 1 fresh := by
  rfl

private theorem afterDown (n : Nat) :
    ways (n+2) 0 down = a n + ways (n+1) 1 fresh := by
  change ways (n+1) 0 downH + ways (n+1) 1 fresh = _
  rw [show ways (n+1) 0 downH = a n + 0 by rfl, Nat.add_zero]

private theorem positive (n : Nat) : 0 < ways (n+1) 1 fresh := by
  change 0 < ways n 0 down + ways n 2 fresh
  exact Nat.add_pos_left (flat n down) _

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a191398_c2.main := by
  constructor
  · intro n
    have h : a (n+2) = a (n+1) + ways (n+1) 1 fresh := first (n+1)
    have hd := afterDown n
    have hp := positive n
    omega
  · decide +kernel
