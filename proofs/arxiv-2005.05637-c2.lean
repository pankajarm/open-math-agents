import OMAStatements.S_arxiv_2005_05637_c2
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

open OMA.S_arxiv_2005_05637_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_05637_c2.main := by
  intro R _ a b c p q r s P Q V S
  have solve (x y u v : R) : x+u*v = y+v*u ↔ y = x+hallBracket u v := by
    unfold hallBracket
    constructor
    · intro h
      rw [←add_sub_assoc,h,add_sub_cancel_right]
    · intro h
      rw [h,←add_sub_assoc,sub_add_cancel]
  rw [solve,solve,solve]
  constructor
  · rintro ⟨hp,hq,hr,h⟩
    refine ⟨hp,hq,hr,?_⟩
    rw [hp,hq,hr] at h
    let t := c*(p+hallBracket a b)+(q+hallBracket a c)*b+(r+hallBracket b c)*a+c*b*a
    suffices hS : S+t = (s+hallBracket p c+hallBracket b q+hallBracket a r+hallBracket a (hallBracket b c))+t by
      exact add_right_cancel hS
    dsimp [t]
    calc
      _ = S+c*(p+hallBracket a b)+(q+hallBracket a c)*b+(r+hallBracket b c)*a+c*b*a := by abel
      _ = s+p*c+b*q+a*r+a*b*c := h.symm
      _ = _ := by unfold hallBracket; noncomm_ring
  · rintro ⟨hp,hq,hr,h⟩
    refine ⟨hp,hq,hr,?_⟩
    rw [hp,hq,hr,h]
    unfold hallBracket
    noncomm_ring
