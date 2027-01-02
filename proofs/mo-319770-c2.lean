import OMAStatements.S_mo_319770_c2
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_319770_c2

theorem OMA.solution : type_of% @OMA.S_mo_319770_c2.main := by
  intro P A _ _ τ _ hp
  refine ⟨?_, ?_, ?_⟩
  · intro f
    constructor
    · intro hf
      have hP : ∀ u v : P, f (u * v, false) = f (u,false) + f (v,false) :=
        fun u v => hf (u,false) (v,false)
      have hz : ∀ u : P, f (u,false) = 0 := by
        intro u
        obtain ⟨v,w,e⟩ := hp u
        have t := congrArg (fun j => f (j,false)) e
        change f (u*w*v,false) = f (v*w,false) at t
        rw [hP,hP,hP,add_assoc,add_comm (f (w,false))] at t
        exact add_right_cancel (t.trans (zero_add _).symm)
      have ht := hf (1,true) (1,true)
      simp [prodTw,hz] at ht
      refine ⟨f (1,true), ⟨ht.symm, ?_⟩, ?_⟩
      · rintro ⟨x,b⟩
        cases b
        · exact hz x
        · simpa [prodTw,hz] using hf (x,false) (1,true)
      · rintro a ⟨_,ha⟩
        exact (ha (1,true)).symm
    · rintro ⟨a,⟨ha,hf⟩,_⟩ ⟨x,b⟩ ⟨y,c⟩
      cases b <;> cases c <;> simp [hf,prodTw,ha]
  · rintro a ⟨x,b⟩ ⟨y,c⟩ ⟨z,d⟩
    cases b <;> cases c <;> cases d <;> simp [carry,prodTw]
  · intro a b
    constructor
    · rintro ⟨d,h⟩
      have t := h (1,false) (1,false)
      simp [carry,prodTw] at t
      refine ⟨d (1,true), ?_⟩
      simpa [carry,prodTw,t.symm] using h (1,true) (1,true)
    · rintro ⟨c,h⟩
      refine ⟨fun z => if z.2 then c else 0, ?_⟩
      rintro ⟨x,i⟩ ⟨y,j⟩
      cases i <;> cases j <;> simp [carry,prodTw,h]
