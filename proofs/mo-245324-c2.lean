import OMAStatements.S_mo_245324_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_245324_c2

theorem OMA.solution : type_of% @OMA.S_mo_245324_c2.main := by
  have zero (f a : ℂ) : comm f a = 0 := by
    unfold OMA.S_mo_245324_c2.comm
    rw [mul_comm,sub_self]
  refine ⟨?_,zero,?_,?_⟩
  · intro f
    constructor
    · rintro ⟨_,h⟩
      have fac : (f-1)*(f+1) = 0 := by
        calc
          _ = f*f - 1 := by ring
          _ = 0 := by rw [h,sub_self]
      rcases mul_eq_zero.mp fac with eq | eq
      · exact Or.inl (sub_eq_zero.mp eq)
      · exact Or.inr (eq_neg_of_add_eq_zero_left eq)
    · rintro (rfl|rfl) <;> simp [admissible]
  · intro c a xs
    simp [ch,zero]
  · intro u h
    have h' : (2 : ℂ) * u = 0 := by
      calc
        _ = u * 1 - (-1) * u := by ring
        _ = 0 := by rw [h,sub_self]
    exact (mul_eq_zero.mp h').resolve_left two_ne_zero
