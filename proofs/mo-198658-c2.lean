import OMAStatements.S_mo_198658_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_198658_c2

theorem OMA.solution : type_of% @OMA.S_mo_198658_c2.main := by
  intro R inst p hp hsum hmul
  constructor
  · intro x y u v
    have hdecomp : x*y - u*v = (x-u)*y + u*(y-v) := by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]
    rw [hdecomp]
    exact (hsum _ _).trans (add_le_add (hmul _ _) (hmul _ _))
  intro x y a b hx hy hsmall
  have hid : b-a = (a*(x-y))*b := by
    rw [mul_sub, hx, sub_mul, one_mul, mul_assoc, hy, mul_one]
  have hdiff : p (b-a) ≤ p a * p (x-y) * p b := by
    rw [hid]
    exact (hmul _ _).trans (mul_le_mul_of_nonneg_right (hmul _ _) (hp _))
  have htri : p b ≤ p (b-a) + p a := by
    have h := hsum (b-a) a
    rw [sub_add_cancel] at h
    exact h
  have hb : p b ≤ 2*p a := by
    have hs := mul_le_mul_of_nonneg_right hsmall (hp b)
    linarith
  refine ⟨hb, hdiff.trans ?_⟩
  have h := mul_le_mul_of_nonneg_left hb (mul_nonneg (hp a) (hp (x-y)))
  linarith
