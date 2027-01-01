import OMAStatements.S_oeis_a203530_c2
import Mathlib.Init

open OMA.S_oeis_a203530_c2

private theorem rowAppend (x : Nat) (xs ys : List Nat) :
    row x (xs ++ ys) = row x xs * row x ys := by
  induction xs with
  | nil => simp [row]
  | cons a xs ih =>
    rw [List.cons_append,row,row,ih,Nat.mul_assoc]

private theorem extendsPair (xs ys : List Nat) :
    pairs xs ∣ pairs (xs ++ ys) := by
  induction xs with
  | nil => exact Nat.one_dvd _
  | cons x xs ih =>
    rw [List.cons_append,pairs,pairs,rowAppend]
    exact Nat.mul_dvd_mul (Nat.dvd_mul_right _ _) ih

private theorem checkShift :
    ∀ i : Fin 15, (first (i.val+1)).length = i.val+1 ∧
      sf i.val ∣ pairs (first (i.val+1)) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a203530_c2.main := by
  refine ⟨?_,?_,?_,?_,checkShift,extendsPair⟩
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
