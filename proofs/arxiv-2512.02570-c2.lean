import OMAStatements.S_arxiv_2512_02570_c2
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2512_02570_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_02570_c2.main := by
  intro p w hw hp M C lift input up red det
  have pos : 0 < p-1 := by omega
  have base : cone p 1 w := by unfold cone; omega
  have least (u v : ℤ) (hc : cone p u v) (hv : M u v ∨ C u v) : above p 1 w u v := by
    obtain ⟨a,ha⟩ := det u v hc hv
    obtain ⟨hu,huv,_⟩ := hc
    have hnonneg : 0 ≤ a := by
      by_contra hh
      have le := mul_le_mul_of_nonneg_left (show a ≤ -1 by omega) pos.le
      linarith
    exact ⟨a,u-1+a,hnonneg,by omega,by omega,by linarith⟩
  have trans {u v x y} : above p 1 w u v → above p u v x y → above p 1 w x y := by
    rintro ⟨a,b,ha,hb,rfl,rfl⟩ ⟨c,d,hc,hd,rfl,rfl⟩
    exact ⟨a+c,b+d,by omega,by omega,by omega,by rw [mul_add]; omega⟩
  have modular (x y : ℤ) : M x y ↔ above p 1 w x y := by
    refine ⟨?_,up 1 w x y (input lift)⟩
    intro h
    obtain ⟨u,v,hc,hm,hv⟩ := red x y h
    exact trans (least u v hc (Or.inl hm)) hv
  refine ⟨modular,?_,fun u v hc hv => least u v hc (Or.inr hv),?_⟩
  · intro x y
    rw [modular]
    constructor
    · exact fun h => ⟨1,w,base,lift,h⟩
    · rintro ⟨u,v,hc,hl,h⟩
      exact trans (least u v hc (Or.inr hl)) h
  · intro u v hc hl min
    obtain ⟨a,b,ha,hb,hu,hv⟩ := least u v hc (Or.inr hl)
    obtain ⟨c,d,hc',hd,hx,hy⟩ := min 1 w base lift
    have hsum : (p-1)*(a+c) = 0 := by linarith
    have := (mul_eq_zero.mp hsum).resolve_left pos.ne'
    have ha0 : a = 0 := by omega
    rw [ha0,mul_zero] at hv
    omega
