import OMAStatements.S_oeis_a119366_c2
import Mathlib.Init

open OMA.S_oeis_a119366_c2

private theorem pairs (A B : List Nat) (f : Nat → Nat → Nat) :
    (A.flatMap fun x => B.map (f x)).length = A.length * B.length := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem size (n : Nat) : (leaves n).length = cat n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [leaves,cat]; rfl
    | succ m =>
      rw [leaves, cat, List.length_flatMap]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [pairs _ _ (fun p q => (if i.val = 0 then 1 else p)+q),
        ih i.val (by omega), ih (m-i.val) (by omega)]

private theorem residues (L : List Nat) :
    bucket 0 L + bucket 1 L + bucket 2 L = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    unfold bucket at ih ⊢
    have h : a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 := by omega
    rcases h with h | h | h <;> simp [List.filter_cons,h] <;> omega

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a119366_c2.main := by
  constructor
  · intro n
    rw [residues, size]
  · decide +kernel
