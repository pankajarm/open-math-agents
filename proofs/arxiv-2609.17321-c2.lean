import OMAStatements.S_arxiv_2609_17321_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2609_17321_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_17321_c2.main := by
  intro K _ A N a b d ε zero mul sub discrete pos small unit na nd
  constructor
  · rintro ⟨u,v,w,z,eq,_,nv,_,nz⟩
    have col : (v,z) ∈ lattice A u v w z :=
      ⟨0,A.zero_mem,1,A.one_mem,by simp⟩
    rw [eq] at col
    obtain ⟨x,hx,y,hy,e⟩ := col
    simp only [Prod.mk.injEq,zero_mul,zero_add] at e
    have estimate : N (y-1) ≤ ε := by
      calc
        _ = N (d*(y-1)) := by rw [mul,unit,one_mul]
        _ = N ((z-1)-(d-1)) := by rw [e.2]; congr 1; ring
        _ ≤ max (N (z-1)) (N (d-1)) := sub _ _
        _ ≤ ε := max_le nz nd
    have ey : y = 1 := by
      by_contra ne
      have t := discrete (y-1) (A.sub_mem hy A.one_mem) (sub_ne_zero.mpr ne)
      exact (not_le_of_gt small) (t.trans estimate)
    refine ⟨-x,A.neg_mem hx,?_⟩
    have ev : b-a*(-x) = v := by rw [e.1,ey]; ring
    rwa [ev]
  · rintro ⟨h,hh,hb⟩
    refine ⟨a,b-a*h,0,d,?_,na,hb,by rwa [zero],nd⟩
    ext q
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨x-h*y,A.sub_mem hx (A.mul_mem hh hy),y,hy,by apply Prod.ext <;> dsimp <;> ring⟩
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨x+h*y,A.add_mem hx (A.mul_mem hh hy),y,hy,by apply Prod.ext <;> dsimp <;> ring⟩
