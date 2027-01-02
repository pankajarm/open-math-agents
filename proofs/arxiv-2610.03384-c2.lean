import OMAStatements.S_arxiv_2610_03384_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2610_03384_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03384_c2.main := by
  intro F J _ B L e r t hL _ ht fr evalR
  have comm (a b) : pair L a b = pair L b a := by
    apply sum_congr rfl
    intro i _
    ring
  have hr : 0 ≤ r e := by
    rw [← evalR r fr]
    apply sum_nonneg
    intro i _
    rw [mul_assoc]
    exact mul_nonneg (hL i) (mul_self_nonneg _)
  refine ⟨hr,?_⟩
  intro x u v _ fu fv h Δ
  have hv := h r fr
  rw [grow,comm v r,comm u r,evalR v fv,evalR u fu] at hv
  have denom : 0 < 1+t*r e := by linarith [mul_nonneg ht hr]
  have e1 : v e * u e = (u e)^2/(1+t*r e) := by
    apply (eq_div_iff denom.ne').mpr
    linear_combination u e * hv
  have e2 := h u fu
  rw [grow,comm v u] at e2
  have changeQ : Δ = t*((x e)^2 - (u e)^2/(1+t*r e)) := by
    dsimp only [Δ]
    rw [h v fv,grow,← e1]
    linear_combination e2
  have low : 0 ≤ (u e)^2/(1+t*r e) := div_nonneg (sq_nonneg _) denom.le
  have high : (u e)^2/(1+t*r e) ≤ (u e)^2 := by
    apply (div_le_iff₀ denom).mpr
    nlinarith [mul_nonneg (sq_nonneg (u e)) (mul_nonneg ht hr)]
  refine ⟨changeQ,?_⟩
  rw [changeQ,abs_mul,abs_of_nonneg ht]
  apply mul_le_mul_of_nonneg_left _ ht
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (x e),sq_nonneg (u e)]
