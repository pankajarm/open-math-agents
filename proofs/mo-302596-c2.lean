import OMAStatements.S_mo_302596_c2
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

open OMA.S_mo_302596_c2

theorem OMA.solution : type_of% @OMA.S_mo_302596_c2.main := by
  intro m n A B C S hA hB
  have symm (a b : Pt) : distP a b = distP b a := by
    unfold distP
    rw [show a.1*b.2 - a.2*b.1 = -(b.1*a.2 - b.2*a.1) by ring,Int.natAbs_neg]
  have prod (D : Fin m → Pt) (h : supportP D C S) :
      (∏ p ∈ S, p ^ ordP D C p) = evalP D C ∧ evalP D C ≠ 0 := by
    constructor
    · unfold ordP evalP
      simp_rw [← Finset.prod_pow_eq_pow_sum]
      rw [Finset.prod_comm, Finset.prod_comm (s := Finset.univ) (t := Finset.univ)]
      apply Finset.prod_congr rfl
      intro i _
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro j _
      let d := distP (D i) (C j)
      change (∏ p ∈ S, p ^ d.factorization p) = d
      have e : (∏ p ∈ d.primeFactors, p ^ d.factorization p) =
          ∏ p ∈ S, p ^ d.factorization p := by
        apply Finset.prod_subset (h i j).2
        intro p _ hp
        have t : d.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
        simp [t]
      exact e.symm.trans (Nat.prod_primeFactors_pow_factorization (h i j).1).symm
    · exact Finset.prod_ne_zero_iff.mpr fun j _ =>
        Finset.prod_ne_zero_iff.mpr fun i _ => (h i j).1
  obtain ⟨pa,na⟩ := prod A hA
  obtain ⟨pb,nb⟩ := prod B hB
  refine ⟨?_,pa,na,nb,?_⟩
  · intro p
    unfold ordP
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      congrArg (fun d : ℕ => d.factorization p) (symm _ _)
  · rw [pa,pb,Nat.mul_comm]
