import OMAStatements.S_mo_486070_c2
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open OMA.S_mo_486070_c2 Finset

variable {R : Type} [Ring R] {n : Nat}

private theorem left_cell (X : Mat n R) (i j : Fin n) (a : R) (s t : Fin n) :
    times (cell i j a) X s t = if s=i then a * X j t else 0 := by
  by_cases hs : s=i
  · simp [times,cell,hs,ite_mul]
  · simp [times,cell,hs]

private theorem right_cell (X : Mat n R) (i j : Fin n) (a : R) (s t : Fin n) :
    times X (cell i j a) s t = if t=j then X s i * a else 0 := by
  by_cases ht : t=j
  · simp [times,cell,ht,mul_ite]
  · simp [times,cell,ht]

private theorem combine (X : Mat n R) (s t : Fin n) :
    (∑ i, ∑ j, cell i j (X i j) s t) = X s t := by
  have h (i : Fin n) : (∑ j, cell i j (X i j) s t) = if s=i then X i t else 0 := by
    by_cases e : s=i <;> simp [cell,e]
  simp [h]

private theorem central_nat (k : Nat) (a : R) : a * k = (k : R) * a := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ,mul_add,add_mul,ih,mul_one,one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_486070_c2.main := by
  intro R _ n q hq X s t
  have l (i j : Fin n) : avg q (times (cell j i (n : R)) X) = X i j := by
    simp only [avg,left_cell]
    rw [Fintype.sum_ite_eq',← mul_assoc,hq,one_mul]
  have r (i j : Fin n) : avg q (times X (cell j i (n : R))) = X i j := by
    simp only [avg,right_cell]
    rw [Fintype.sum_ite_eq',central_nat n,← mul_assoc,hq,one_mul]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [l]
    exact combine X s t
  · simp only [r]
    exact combine X s t
  · have row (i : Fin n) :
        (∑ j, times (cell i j (1 : R)) (cell j i (n : R)) s t) =
          if s=i then (if t=i then (n:R)^2 else 0) else 0 := by
      by_cases a : s=i <;> by_cases b : t=i <;>
        simp [left_cell,cell,a,b,pow_two]
    simp [row,eq_comm]
  · funext i j
    by_cases hi : i=s <;> by_cases hj : j=s <;>
      simp [right_cell,left_cell,hi,hj,cell]
  · intro a b h
    simpa [cell] using congrFun (congrFun h s) s
  · intro a b
    funext i j
    by_cases hi : i=s <;> by_cases hj : j=s <;>
      simp [left_cell,cell,hi,hj]
