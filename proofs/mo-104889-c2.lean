import OMAStatements.S_mo_104889_c2
import Mathlib.Tactic.Ring

open OMA.S_mo_104889_c2

private theorem composition (a b x y : Int) :
    form ((a-b)*x-7*b*y) (4*b*x+(a+b)*y) = (a^2+27*b^2)*form x y := by
  unfold form
  ring

private theorem scaled (x y q : Int) (h : form x y = q) :
    form (q*x) (q*y) = q^3 := by
  calc
    _ = q^2 * form x y := by unfold form; ring
    _ = _ := by rw [h]; ring

theorem OMA.solution : type_of% @OMA.S_mo_104889_c2.main := by
  rintro q ⟨u,v,h⟩
  have all (a b t : Int) : represented ((a^2+27*b^2-t^3)*q^3) := by
    refine ⟨(a-b)*(q*u)-7*b*(q*v),4*b*(q*u)+(a+b)*(q*v),t*q,?_⟩
    rw [composition,scaled u v q h]
    ring
  refine ⟨all,?_,?_,?_,?_⟩
  · exact all 1 0 (-1)
  · exact all 5 0 3
  · exact all 2 1 (-1)
  · exact all 34 9 15
