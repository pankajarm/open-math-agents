import OMAStatements.S_arxiv_2310_10223_c2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2310_10223_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_10223_c2.main := by
  intro F _ a x y h₁ h₂ u v z b c
  have hx : x 1*x 2 = u+b*y 3 := by
    unfold u U b
    rw [h₁]
    ring
  have hy : y 3*y 2 = v+c*x 1 := by
    unfold v V c
    rw [h₂]
    ring
  have hz : x 2*y 2 = z+b*c := by
    unfold z Z b c
    ring
  have yz : y 3*z = v*x 2+c*u := by
    linear_combination x 2*hy + c*hx - y 3*hz
  have zx : z*x 1 = u*y 2+b*v := by
    linear_combination y 2*hx + b*hy - x 1*hz
  refine ⟨hx,yz,hz,zx,?_,?_,?_,?_,?_,?_⟩
  · rw [mul_comm,hy]
  · linear_combination x 1*yz + v*hx
  · linear_combination x 2*hy + c*hx
  · linear_combination z*hx + b*yz
  · linear_combination y 2*yz + v*hz
  · linear_combination y 2*hx + b*hy
