import OMAStatements.S_mo_304030_c2
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

open OMA.S_mo_304030_c2

theorem OMA.solution : type_of% @OMA.S_mo_304030_c2.main := by
  intro S _
  refine ⟨?_,?_,?_⟩
  · constructor
    · exact fun p => ⟨0,rfl⟩
    · rintro p q ⟨t,h⟩
      exact ⟨t,h.symm⟩
    · rintro p q r ⟨t,h⟩ ⟨u,k⟩
      refine ⟨q.1 + q.2 + t + u,?_⟩
      calc
        _ = (p.1 + q.2 + t) + (q.1 + r.2 + u) := by ring
        _ = (q.1 + p.2 + t) + (r.1 + q.2 + u) := by rw [h,k]
        _ = _ := by ring
  · constructor
    · intro h
      obtain ⟨t,ht⟩ := h (1,0) (0,0)
      exact ⟨t,by simpa [add_comm] using ht⟩
    · rintro ⟨X,hX⟩ p q
      have absorbs (s : S) : s*X+s = s*X := by
        simpa [mul_add] using congrArg (fun y => s*y) hX
      let a := p.1+q.2
      let b := q.1+p.2
      refine ⟨a*X+b*X,?_⟩
      change a+(a*X+b*X) = b+(a*X+b*X)
      calc
        _ = (a*X+a)+b*X := by ring
        _ = a*X+b*X := by rw [absorbs]
        _ = a*X+(b*X+b) := by rw [absorbs b]
        _ = _ := by ring
  · rintro R _ v p q ⟨t,ht⟩
    have h := congrArg v ht
    simp only [map_add] at h
    have he := add_right_cancel h
    exact sub_eq_sub_iff_add_eq_add.mpr he
