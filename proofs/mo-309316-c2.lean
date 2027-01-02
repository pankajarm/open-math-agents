import OMAStatements.S_mo_309316_c2
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

open OMA.S_mo_309316_c2 Finset

variable {K Ω : Type} [CommRing K] [Fintype Ω] {n : Nat}

private theorem distribute (s : Finset (Fin n)) (a : K) (x : Fin n → K) :
    a * (∑ i ∈ s, x i) = ∑ i ∈ s, a * x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih => rw [sum_insert hb,sum_insert hb,mul_add,ih]

private theorem square_sum (x : Fin n → K) :
    (∑ i, x i)^2 = ∑ i, ∑ j, x i * x j := by
  rw [pow_two,distribute]
  apply sum_congr rfl
  intro i _
  rw [mul_comm,distribute]

private theorem mean_sum (p : Ω → K) (f : Ω → Fin n → K) :
    mean p (fun w => ∑ i, f w i) = ∑ i, mean p (fun w => f w i) := by
  unfold mean
  simp only [distribute]
  rw [sum_comm]

private theorem diagonal (i : Fin n) (a b : K) :
    (∑ j, if i = j then a else b) = a + ((n : K)-1)*b := by
  have h (j : Fin n) : (if i = j then a else b) = (if i = j then a-b else 0) + b := by
    split <;> ring
  simp only [h,sum_add_distrib,Finset.sum_ite_eq,mem_univ,if_true,
    sum_const,Finset.card_fin,nsmul_eq_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_309316_c2.main := by
  intro K Ω _ _ N M X p u v m hm
  have entry (i j : Fin N) :
      mean p (fun w => (∑ k, X w i k * X w j k)^2) =
        if i = j then (M:K)*(u+((M:K)-1)*v) else (M:K)*m^2 := by
    simp_rw [square_sum,mean_sum,hm]
    by_cases h : i = j
    · simp only [if_pos h,diagonal,sum_const,Finset.card_fin,nsmul_eq_mul]
    · simp only [if_neg h,diagonal,mul_zero,add_zero,sum_const,Finset.card_fin,nsmul_eq_mul]
  unfold gramSquare
  simp_rw [mean_sum,entry,diagonal]
  rw [sum_const,Finset.card_fin,nsmul_eq_mul]
  ring
