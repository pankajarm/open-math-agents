import OMAStatements.S_arxiv_2006_10209_c2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_arxiv_2006_10209_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10209_c2.main := by
  intro P L _ _ _ A d bound hd gram
  classical
  let n := Fintype.card P
  let b := Fintype.card L
  let N := (n+1)^b + 1
  have hN : 0 < N := Nat.succ_pos _
  let line (u : P → Fin N) (l : L) := ∑ q, A q l * (u q).val
  let tot (u : P → Fin N) := ∑ q, (u q).val
  have recover (u : P → Fin N) (p : P) :
      ∑ l, A p l*line u l = tot u + d p*(u p).val := by
    simp only [line, Finset.mul_sum, ←mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, gram, add_mul, one_mul, Finset.sum_add_distrib]
    simp [tot]
  have bounded (u : P → Fin N) (l : L) : line u l < (n+1)*N := by
    calc
      line u l ≤ ∑ _q : P, N := by
        apply Finset.sum_le_sum
        intro q _
        exact (Nat.mul_le_mul_right _ (bound q l)).trans (by simpa using (u q).isLt.le)
      _ = n*N := by simp [n]
      _ < _ := by rw [Nat.add_mul,one_mul]; omega
  let encode (u : P → Fin N) (l : L) : Fin ((n+1)*N) := ⟨line u l,bounded u l⟩
  have inject : Function.Injective encode := by
    intro u v h
    have eq (p : P) : tot u + d p*(u p).val = tot v + d p*(v p).val := by
      rw [← recover,← recover]
      apply Finset.sum_congr rfl
      intro l _
      have e : line u l = line v l := congrArg Fin.val (congrFun h l)
      rw [e]
    have same : tot u = tot v := by
      rcases lt_trichotomy (tot u) (tot v) with a|a|a
      · apply False.elim
        apply (not_le.mpr a)
        apply Finset.sum_le_sum
        intro p _
        exact (Nat.le_of_mul_le_mul_left (by have := eq p; omega) (hd p))
      · exact a
      · apply False.elim
        apply (not_le.mpr a)
        apply Finset.sum_le_sum
        intro p _
        exact (Nat.le_of_mul_le_mul_left (by have := eq p; omega) (hd p))
    funext p
    apply Fin.ext
    have e := eq p
    rw [same] at e
    exact Nat.eq_of_mul_eq_mul_left (hd p) (Nat.add_left_cancel e)
  have count : N^n ≤ ((n+1)*N)^b := by
    simpa only [Fintype.card_fun,Fintype.card_fin,n,b] using Fintype.card_le_of_injective encode inject
  have card : n ≤ b := by
    apply le_of_not_gt
    intro bad
    have lo : N^(b+1) ≤ N^n := Nat.pow_le_pow_right hN bad
    rw [mul_pow] at count
    rw [pow_succ] at lo
    have strict := Nat.mul_lt_mul_of_pos_right (show (n+1)^b < N by exact Nat.lt_succ_self _)
      (Nat.pow_pos hN (n:=b))
    rw [mul_comm (N^b)] at lo
    exact (not_lt_of_ge (lo.trans count)) strict
  refine ⟨card,?_⟩
  intro i
  change 0 ≤ rankThreeKL n b i
  unfold rankThreeKL
  split <;> first | omega | split <;> omega
