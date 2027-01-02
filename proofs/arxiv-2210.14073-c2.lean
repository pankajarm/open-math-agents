import OMAStatements.S_arxiv_2210_14073_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2210_14073_c2

open Finset

private theorem ratio (R : ℕ → ℕ → Prop) (w : ℕ → ℝ) (C : ℝ) (pos : ∀ i, 0 < w i) :
    bounded R w C ↔ ∀ j (S : Finset ℕ), (∀ i ∈ S, R i j) →
      (∑ i ∈ S, w j / w i) ≤ C := by
  constructor
  · intro bound j S hs
    let A (i k : ℕ) := if k = j then (if i ∈ S then 1/w i else 0) else 0
    have unit : unitMass R w A := by
      refine ⟨?_,?_,?_⟩
      · intro i k
        unfold A
        split
        · split
          · exact (one_div_pos.mpr (pos _)).le
          · exact le_rfl
        · exact le_rfl
      · intro i k h
        by_cases eq : k = j
        · subst k
          simp [A,show i ∉ S from fun hi => h (hs i hi)]
        · simp [A,eq]
      · intro i T
        simp only [A, Finset.sum_ite_eq']
        by_cases hj : j ∈ T <;> by_cases hi : i ∈ S <;>
          simp [hj,hi,one_div,(pos i).ne']
    apply le_trans _ (bound A unit j S hs)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simp [A,hi,div_eq_mul_inv]
  · intro bound A hu j S hs
    apply le_trans _ (bound j S hs)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have row : w i * A i j ≤ 1 := by simpa using hu.2.2 i {j}
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (pos j).le
    rw [←one_div,le_div_iff₀ (pos i),mul_comm]
    exact row

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14073_c2.main := by
  intro R
  refine ⟨ratio R,?_⟩
  intro N near
  have pos (i : ℕ) : 0 < (i:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  apply (ratio R _ _ pos).mpr
  intro j S hs
  have sub : S ⊆ range (N+1) ∪ {j-1,j,j+1} := by
    intro i hi
    have h := near i j (hs i hi)
    simp only [mem_union,mem_range,mem_insert,mem_singleton]
    omega
  have card : S.card ≤ N+4 := by
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    rw [card_range]
    have a := card_insert_le (j-1) ({j,j+1} : Finset ℕ)
    have b := card_insert_le j ({j+1} : Finset ℕ)
    rw [card_singleton] at b
    omega
  calc
    _ ≤ ∑ _i ∈ S, ((N:ℝ)+2) := by
      apply sum_le_sum
      intro i hi
      apply (div_le_iff₀ (pos i)).mpr
      have h : j ≤ N+i+1 := by have := near i j (hs i hi); omega
      have hj : (j:ℝ) ≤ ((N+i+1:ℕ):ℝ) := Nat.cast_le.mpr h
      simp only [Nat.cast_add,Nat.cast_one] at hj
      have np := Nat.cast_nonneg (α:=ℝ) N
      have ip := Nat.cast_nonneg (α:=ℝ) i
      linarith [mul_nonneg np ip]
    _ = (S.card:ℝ)*(N+2) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right
      · simpa using (Nat.cast_le (α:=ℝ)).mpr card
      · linarith [Nat.cast_nonneg (α:=ℝ) N]
