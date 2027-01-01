import OMAStatements.S_oeis_a338488_c2
import Mathlib.Init

open OMA.S_oeis_a338488_c2

private theorem joinAt (xs ys : List Int) (x : Int) (a b : Bool) :
    changes a (xs ++ x :: ys) b =
      changes a xs (decide (0 < x)) + changes (decide (0 < x)) ys b := by
  induction xs generalizing a with
  | nil => rfl
  | cons z zs ih =>
    rw [List.cons_append,changes,ih,changes,Nat.add_assoc]

private theorem reflect (xs : List Int) (a b : Bool) :
    changes a xs.reverse b = changes b xs a := by
  have hs (p q : Bool) : step p q = step q p := by
    cases p <;> cases q <;> rfl
  induction xs generalizing b with
  | nil => exact hs a b
  | cons x xs ih =>
    rw [List.reverse_cons,joinAt,ih,changes,changes,hs _ b,Nat.add_comm]

private theorem center (xs : List Int) :
    regions (xs ++ 2 :: xs.reverse) = changes false xs true := by
  unfold regions
  rw [joinAt,reflect]
  change (changes false xs true + changes false xs true)/2 = changes false xs true
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a338488_c2.main := by
  refine ⟨center,?_,?_⟩
  · unfold exampleAt
    decide +kernel
  · unfold exampleAt
    decide +kernel
