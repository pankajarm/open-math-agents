import OMAStatements.S_arxiv_2412_04890_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2412_04890_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_04890_c2.main := by
  intro k p t kp
  have reduced (h d e f : Vec) :
      first k p t d e f - boundary k p t h d e f = k*t*h.2.1 - p*h.2.2 := by
    simp [first,cross,dot,jerk,boundary]
    have kn := kp.ne'
    field_simp
    ring
  refine ⟨reduced,?_⟩
  constructor
  · intro el
    have vanish (h : Vec) : k*t*h.2.1 - p*h.2.2 = 0 := by
      rw [← reduced h 0 0 0, el, sub_self]
    have kt : k*t = 0 := by simpa using vanish (0,1,0)
    have pp : p = 0 := by simpa using vanish (0,0,1)
    simp [jerk,kt,pp]
  · intro circle h d e f
    have kt : k*t = 0 := congrArg (fun x : Vec => x.2.2) circle
    have pp : p = 0 := congrArg (fun x : Vec => x.2.1) circle
    apply sub_eq_zero.mp
    rw [reduced,kt,pp]
    ring
