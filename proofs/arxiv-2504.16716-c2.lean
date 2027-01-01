import OMAStatements.S_arxiv_2504_16716_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2504_16716_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16716_c2.main := by
  classical
  intro F K instF fint dec instK ch n hn ψ χ q h0 hadd horth hexp hsel
  have psiSum (f : Fin n → F) (s : Finset (Fin n)) :
      ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,hadd,ih]
  have count (t : F) : powerSum n ψ t ^ n =
      ∑ x : Fin n → F, ψ (t * ∑ i, x i^n) := by
    unfold powerSum
    rw [Fintype.sum_pow]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum,psiSum]
  have total : (∑ t : F, powerSum n ψ t ^ n) = q * affine F K n := by
    simp only [count]
    rw [Finset.sum_comm]
    unfold affine
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [horth]
    split <;> simp
  have hz : powerSum n ψ 0 = q := by simp [powerSum,h0,q]
  have rest : (∑ t ∈ Finset.univ.erase (0:F), powerSum n ψ t ^ n) =
      (q - 1) * ∑ b : Fin n → Fin (n-1), if allowed b then ∏ i, gauss ψ (χ (b i)) else 0 := by
    calc
      _ = ∑ t ∈ Finset.univ.erase (0:F), ∑ b : Fin n → Fin (n-1),
          (∏ i, gauss ψ (χ (b i))) * (∏ i, χ (b i) t) := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [hexp t (Finset.mem_erase.mp ht).1,Fintype.sum_pow]
        simp only [Finset.prod_mul_distrib]
      _ = _ := by
        rw [Finset.sum_comm,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        rw [← Finset.mul_sum,hsel]
        split <;> ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0:F)),hz,rest] at total
  rw [mul_sub,← total]
  ring
