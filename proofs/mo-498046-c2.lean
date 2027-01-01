import OMAStatements.S_mo_498046_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_498046_c2

theorem OMA.solution : type_of% @OMA.S_mo_498046_c2.main := by
  intro K _ a b c d e f g x h
  have key : nextSept a b c d e f g (x^2) =
      -sept a b c d e f g x * sept a b c d e f g (-x) := by
    calc
      _ = -sept a b c d e f g x * sept a b c d e f g (-x) + (g^2-1) := by
        unfold nextSept sept
        ring
      _ = _ := by rw [h,sub_self,add_zero]
  refine ⟨key,?_,?_⟩
  · rw [key,mul_eq_zero,neg_eq_zero]
  · intro he hn
    apply (eq_div_iff hn).mpr
    apply eq_neg_of_add_eq_zero_left
    rw [← he]
    unfold sept oddPart evenPart
    ring
