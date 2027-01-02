import OMAStatements.S_arxiv_2502_16673_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2502_16673_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16673_c2.main := by
  intro Ω Z W _ _ _ p D y A b L r α hp _ hr _ _ risk
  constructor
  · intro h sol S bad
    apply le_of_mul_le_mul_right _ hr
    rw [sum_mul]
    calc
      _ ≤ ∑ ω ∈ S, p ω * loss (D ω) (y ω) A b := by
        apply sum_le_sum
        intro ω hω
        apply mul_le_mul_of_nonneg_left _ (hp ω)
        apply le_of_not_gt
        intro lt
        exact bad ω hω ⟨A,b,h,lt.le,sol,rfl⟩
      _ ≤ ∑ ω, p ω * loss (D ω) (y ω) A b := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ S)
        intro ω _ _
        apply mul_nonneg (hp ω)
        apply sum_nonneg
        intro i _
        exact add_nonneg (sq_nonneg _) (sum_nonneg fun j _ => sq_nonneg _)
      _ ≤ _ := risk
  · intro ω A' b' h v inBall sol ker norm
    apply Set.eq_univ_of_forall
    intro t
    refine ⟨A',b',h + (t-L h) • v,inBall,?_,?_⟩
    · rw [←sol]
      funext i
      have hi : ∑ j, A' i j*v j = 0 := congrFun ker i
      unfold applyA
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
      have z : ∑ j, A' i j*((t-L h)*v j) = (t-L h)*∑ j, A' i j*v j := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      rw [z,hi,mul_zero,add_zero]
    · rw [map_add,map_smul,norm,smul_eq_mul,mul_one,add_sub_cancel]
