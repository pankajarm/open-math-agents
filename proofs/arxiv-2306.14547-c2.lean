import OMAStatements.S_arxiv_2306_14547_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2306_14547_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_14547_c2.main := by
  intro I X fi U J C row c
  let A (i j : I) := J (U i * U j)
  let f (p : I × I) := A p.1 p.2 * c p.1 * c p.2
  let g (p : I × I) := c p.1^2 * c p.2^2
  let S := ∑ i, c i ^ 4
  have lin : J ((∑ i, c i^3 • U i)^2) = ∑ p, f p * g p := by
    rw [sq, Fintype.sum_prod_type, Finset.sum_mul, map_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum, map_sum]
    apply sum_congr rfl
    intro j _
    have eq : c i ^ 3 • U i * (c j ^ 3 • U j) = (c i^3*c j^3) • (U i*U j) := by
      funext x
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [eq, map_smul, smul_eq_mul]
    dsimp [f, g, A]
    ring
  have left : (∑ i, ∑ j, A i j ^ 2 * c i ^ 4) ≤ C^2*S := by
    unfold S
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (row i) (by nlinarith [sq_nonneg (c i ^ 2)])
  have right : (∑ i, ∑ j, A i j ^ 2 * c j ^ 4) ≤ C^2*S := by
    rw [sum_comm]
    have symm (i j : I) : A i j = A j i := by simp [A, mul_comm]
    exact le_trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [symm j i])) left
  have hF : (∑ p, f p^2) ≤ C^2*S := by
    rw [Fintype.sum_prod_type]
    have double : 2 * (∑ i, ∑ j, f (i,j)^2) ≤
        (∑ i, ∑ j, A i j ^ 2 * c i ^ 4) + (∑ i, ∑ j, A i j ^ 2 * c j ^ 4) := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      rw [mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro j _
      dsimp [f]
      nlinarith [sq_nonneg (A i j * (c i^2 - c j^2))]
    linarith
  have hG : (∑ p, g p^2) = S^2 := by
    rw [Fintype.sum_prod_type, sq]
    unfold S
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp [g]
    ring
  rw [lin]
  apply le_trans (sum_mul_sq_le_sq_mul_sq univ f g)
  rw [hG]
  exact le_trans (mul_le_mul_of_nonneg_right hF (sq_nonneg S))
    (le_of_eq (by unfold S; ring))
