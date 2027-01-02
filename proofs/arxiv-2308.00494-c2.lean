import OMAStatements.S_arxiv_2308_00494_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2308_00494_c2

open Finset

private theorem pairEnergy (x v w : Vec) (t : ℝ) :
    energy (foot x v t 0) + energy (foot x w t 0) =
    2*energy x - 2*t*(∑ i, x i*(v i+w i)) + t^2*(energy v+energy w) := by
  simp only [energy,foot,←Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_00494_c2.main := by
  intro E pos law
  have characteristic (s t : ℝ) (x v : Vec) : gas E t x v = gas E s (foot x v t s) v := by
    have back : foot (foot x v t s) v s 0 = foot x v t 0 := by
      funext i
      unfold foot
      ring
    unfold gas
    rw [back]
  refine ⟨fun _ _ _ => pos _,characteristic,?_,?_⟩
  · intro t x v w u z mom kin
    have sq : energy (foot x v t 0) + energy (foot x w t 0) =
        energy (foot x u t 0) + energy (foot x z t 0) := by
      rw [pairEnergy,pairEnergy,kin]
      simp only [mom]
    unfold gas
    rw [←law,←law,sub_eq_zero]
    congr 1
    linarith only [sq,kin]
  · intro Ω inflow F hits move data t x v ht hx
    obtain ⟨s,hs,st,inside,edge⟩ := hits t x v ht hx
    rw [move s t x v hs st hx inside,data s _ v hs edge]
    exact (characteristic s t x v).symm
