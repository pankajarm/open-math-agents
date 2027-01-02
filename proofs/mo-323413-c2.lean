import OMAStatements.S_mo_323413_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_323413_c2

theorem OMA.solution : type_of% @OMA.S_mo_323413_c2.main := by
  intro r hr
  have test (x t : ℤ) : cycle r (x,r*t) := ⟨t,by dsimp; ring⟩
  have value (c : Cochain) (t : ℤ) (e : c.2 = r*t) : beta r c = t%2 := by
    rw [beta,e,← mul_assoc,Int.mul_ediv_cancel_left _ (by omega)]
  have param (c : Cochain) (e : cycle r c) : ∃ t, c.2 = r*t := by
    obtain ⟨t,ht⟩ := e
    rw [mul_assoc] at ht
    exact ⟨t,mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) ht⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro c d hc hd
    obtain ⟨t,ht⟩ := param c hc
    obtain ⟨s,hs⟩ := param d hd
    unfold code
    rw [value c t ht,value d s hs,Prod.mk.injEq]
    constructor
    · rintro ⟨u,v,w,hu,hw⟩
      have h : s = t + 2*w := by
        apply mul_left_cancel₀ (show r ≠ 0 by omega)
        rw [← hs,hw,ht]
        ring
      rw [hu,h,show 2*r*v = 2*(r*v) by ring]
      constructor <;> omega
    rintro ⟨hx,hy⟩
    let w := (s-t)/2
    refine ⟨(d.1-c.1)/2,0,w,by rw [mul_zero]; omega,?_⟩
    have h : s = t + 2*w := by unfold w; omega
    rw [hs,ht,h]
    ring
  · intro i j
    refine ⟨(i,r*j),test _ _,?_⟩
    rw [code,value _ j rfl]
  · constructor
    · intro h
      have a := h (0,r*1) (test _ _)
      rw [value _ 1 rfl] at a
      simpa [reduce] using a.symm
    intro h c hc
    obtain ⟨t,ht⟩ := param c hc
    change beta r c = c.2 % 2
    rw [value c t ht,ht,Int.mul_emod,h,one_mul,Int.emod_emod]
  · intro h
    have a : reduce (0,r*1) = (0,0) := by simp [reduce,h]
    have b : beta r (0,r*1) = 1 := value _ 1 rfl
    refine ⟨(0,r*1),test _ _,a,b,?_⟩
    rintro ⟨u,hu⟩
    rw [b,a] at hu
    simp at hu
