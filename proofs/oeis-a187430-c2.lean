import OMAStatements.S_oeis_a187430_c2
import Mathlib.Data.Nat.Choose.Basic

open OMA.S_oeis_a187430_c2

private theorem edge (n : Nat) :
    (∀ h, 2*n < h → walks n h = 0) ∧ walks n (2*n) = 1 := by
  induction n with
  | zero =>
    exact ⟨fun h hh => by rw [walks, if_neg (by omega)], rfl⟩
  | succ n ih =>
    constructor
    · intro h hh
      rw [walks, if_neg (by omega), if_neg (by omega),
        ih.1 _ (by omega), ih.1 _ (by omega), ih.1 _ (by omega), ih.1 _ (by omega)]
    · rw [walks, if_neg (by omega), if_neg (by omega),
        ih.1 _ (by omega), ih.1 _ (by omega), ih.1 _ (by omega),
        show 2*(n+1)-2 = 2*n by omega, ih.2]

private theorem nearEdge (n : Nat) : walks (n+1) (2*n+1) = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := edge (n+1)
    rw [walks, if_neg (by omega), if_neg (by omega),
      h.1 _ (by omega), h.1 _ (by omega), show 2*(n+1)+1-1 = 2*(n+1) by omega,
      h.2, show 2*(n+1)+1-2 = 2*n+1 by omega, ih]
    omega

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a187430_c2.main := by
  refine ⟨fun n => ⟨(edge n).1,(edge n).2,nearEdge n⟩, ?_⟩
  decide +kernel
