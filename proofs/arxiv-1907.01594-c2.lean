import OMAStatements.S_arxiv_1907_01594_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_1907_01594_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_01594_c2.main := by
  intro A J L e B T Q a b c norm ub ut uq
  obtain ⟨j,hj⟩ := norm
  constructor
  · rintro ⟨l,m,n⟩
    have d := l j e
    rw [(ub e).1,hj] at d
    have ha : a = -1/2 := by linarith only [d]
    have f := m j e e
    rw [(ut e e).1,(ub e).1,hj,ha] at f
    have hb : b = 1/2 := by linarith only [f]
    have g := n j e e e
    rw [(uq e e e).1,(ut e e).1,(ub e).1,(ub e).1,hj,ha,hb] at g
    have hc : c = -5/8 := by linarith only [g]
    refine ⟨ha,hb,hc,?_⟩
    intro i x y z
    have w := n i x y z
    obtain ⟨h,k,r,s⟩ := uq x y z
    rw [h,k,r,s,ha,hb,hc] at w
    linarith only [w]
  · rintro ⟨rfl,rfl,rfl,h⟩
    refine ⟨?_,?_,?_⟩
    · intro i x
      rw [(ub x).1,(ub x).2]
      ring
    · intro i x y
      obtain ⟨a,b,c⟩ := ut x y
      rw [a,b,c]
      ring
    · intro i x y z
      obtain ⟨a,b,c,d⟩ := uq x y z
      rw [a,b,c,d]
      linarith only [h i x y z]
