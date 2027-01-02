import OMAStatements.S_mo_150558_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_150558_c2

theorem OMA.solution : type_of% @OMA.S_mo_150558_c2.main := by
  intro I p add sub sym pos mass conv
  refine ⟨?_, ?_, ?_⟩
  · intro t s x y ht hs
    have h := conv t s (-x) y ht hs
    rw [neg_neg] at h
    have expand : (fun z => reflect p t x z * reflect p s y z) =
        fun z => (p t x z * p s y z + p t (-x) z * p s (-y) z) +
          (p t (-x) z * p s y z + p t x z * p s (-y) z) := by
      funext z
      unfold reflect
      ring
    rw [expand, add, add, add, conv t s x y ht hs, h]
    rfl
  · intro t s x y ht hs
    have h := conv t s (-x) y ht hs
    rw [neg_neg] at h
    have expand : (fun z => absorb p t x z * absorb p s y z) =
        fun z => (p t x z * p s y z + p t (-x) z * p s (-y) z) -
          (p t (-x) z * p s y z + p t x z * p s (-y) z) := by
      funext z
      unfold absorb
      ring
    rw [expand, sub, add, add, conv t s x y ht hs, h]
    rfl
  · intro t x ht _
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold absorb
      rw [sym t x 0 ht, neg_zero, sub_self]
    · unfold reflect
      rw [add, mass t x ht]
    · unfold absorb
      rw [sub]
      linarith [mass t x ht]
    · unfold absorb
      rw [sub]
      linarith [mass t x ht, pos t (-x) ht]
