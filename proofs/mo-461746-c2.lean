import OMAStatements.S_mo_461746_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_461746_c2

theorem OMA.solution : type_of% @OMA.S_mo_461746_c2.main := by
  intro K _
  have D : ∀ x : V K, d1 x = (-(2*x.2.1),2*x.2.2,-x.1) := by
    intro x
    simp [d1,lin,br,mul_comm]
  refine ⟨?_,?_,?_⟩
  · intro x
    simp [d2,alt,br]
    <;> ring
  · constructor
    · intro h h2
      have t : ((0,1,0) : V K) = (0,0,0) := h.1 (by rw [D,D]; simp [h2])
      simp at t
    · intro h
      let g := fun x : V K => (-x.2.2, -x.1/2, x.2.1/2)
      have left : Function.LeftInverse g (d1 (K := K)) := by
        rintro ⟨a,b,c⟩
        rw [D]
        simp [g,h]
        <;> field_simp <;> simp
      have right : Function.RightInverse g (d1 (K := K)) := by
        rintro ⟨a,b,c⟩
        rw [D]
        simp [g]
        <;> field_simp <;> simp
      exact ⟨left.injective,right.surjective⟩
  · rintro h ⟨a,b,c⟩
    constructor
    · simp [D,h]
    constructor
    · rintro ⟨y,e⟩
      simp [D,h] at e
      exact ⟨e.1.symm,e.2.1.symm⟩
    · rintro ⟨ha,hb⟩
      change a = 0 at ha
      change b = 0 at hb
      exact ⟨(-c,0,0),by simp [D,h,ha,hb]⟩
