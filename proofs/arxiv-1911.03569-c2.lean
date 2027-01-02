import OMAStatements.S_arxiv_1911_03569_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_arxiv_1911_03569_c2

open Finset

private theorem atZero {F : Type} [Field F] (s : F) (P : Coeff F)
    (k : ℕ) (h : ∀ i, 0 < i → i ≤ k → s^i * P i (k-i) = 0) :
    ev s 1 P k = P 0 k := by
  unfold ev
  rw [sum_eq_single 0]
  · simp
  · intro i hi hn
    simpa using h i (Nat.pos_of_ne_zero hn) (by rw [mem_range] at hi; omega)
  · simp

private theorem atLast {F : Type} [Field F] (t : F) (P : Coeff F)
    (k : ℕ) (h : ∀ i, i < k → t^(k-i) * P i (k-i) = 0) :
    ev 1 t P k = P k 0 := by
  unfold ev
  rw [sum_eq_single k]
  · simp
  · intro i hi hn
    rw [mem_range] at hi
    simpa using h i (by omega)
  · simp

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_03569_c2.main := by
  intro F _ n hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P k
    exact ⟨atZero _ P k (by intro i h _; simp [zero_pow h.ne']),
      atLast _ P k (by intro i h; simp [zero_pow (by omega : k-i ≠ 0)])⟩
  · intro s t g
    let P : Coeff F := fun i j => if i = 0 then g j else 0
    let Q : Coeff F := fun i j => if j = 0 then g i else 0
    refine ⟨P,Q,?_,?_⟩
    · intro k
      rw [atZero s P k (by intro i hi _; simp [P,hi.ne'])]
      simp [P]
    · intro k
      rw [atLast t Q k (by intro i hi; simp [Q,show k-i ≠ 0 by omega])]
      simp [Q]
  · intro a b s t P k
    unfold ev
    apply sum_congr rfl
    intro i _
    unfold scale
    rw [mul_pow, mul_pow]
    ring
  · intro s hs
    funext P
    apply propext
    unfold vanish
    apply forall_congr'
    intro k
    have h : ev s 1 P k = s^k * ev 1 s⁻¹ P k := by
      unfold ev
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have hk : i ≤ k := by rw [mem_range] at hi; omega
      have hp : s^k = s^i*s^(k-i) := by rw [← pow_add, Nat.add_sub_of_le hk]
      rw [hp, inv_pow, one_pow, one_pow]
      have hm := pow_ne_zero (k-i) hs
      field_simp
    simp [h, pow_ne_zero k hs]
  · intro s t h
    let P : Coeff F := fun i j => if i = 1 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -s else 0
    have first (a : F) : ev a 1 P 1 = -s+a := by
      simp [ev, sum_range_succ, P]
    have hv : vanish n s 1 P := by
      intro k hk
      by_cases he : k = 1
      · rw [he, first, neg_add_cancel]
      apply sum_eq_zero
      intro i hi
      simp [P,show ¬ (i=1 ∧ k-i=0) by rw [mem_range] at hi; omega,
        show ¬ (i=0 ∧ k-i=1) by omega]
    change vanish n s 1 = vanish n t 1 at h
    rw [h] at hv
    have H := hv 1 hn
    rw [first] at H
    exact neg_add_eq_zero.mp H
