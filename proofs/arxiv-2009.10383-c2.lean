import OMAStatements.S_arxiv_2009_10383_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_arxiv_2009_10383_c2

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10383_c2.main := by
  intro k X _ P B T h d α M hk hp overlap bound
  have point (a p q : ℝ) (hp' : 0 ≤ p) (hq : 0 ≤ q) (b : Bool) :
      min p q * (2*h^2) ≤ p*(a - (if b then h else -h))^2 +
        q*(a - (if !b then h else -h))^2 := by
    have H := mul_nonneg (le_min hp' hq) (sq_nonneg a)
    apply le_trans _ (add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left p q) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right p q) (sq_nonneg _)))
    cases b <;> simp <;> linarith
  let R := risk P B T h
  have pair (v : Code k) (i : Fin k) : α*(2*h^2) ≤ R v i + R (toggle i v) i := by
    apply le_trans (mul_le_mul_of_nonneg_right (overlap v i) (by positivity))
    unfold R risk
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    simpa [toggle] using point (T i x-B i) _ _ (hp v x) (hp (toggle i v) x) (v i)
  have coord (i : Fin k) :
      (Fintype.card (Code k) : ℝ) * (α*h^2) ≤ ∑ v, R v i := by
    have inv : Function.Involutive (toggle i) := by
      intro v
      funext j
      by_cases hj : j = i <;> simp [toggle, hj]
    let e : Code k ≃ Code k := ⟨toggle i, toggle i, inv, inv⟩
    have reindex : (∑ v, R (toggle i v) i) = ∑ v, R v i :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => pair v i)
    rw [Finset.sum_add_distrib, reindex, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum
    linarith
  have low := Finset.sum_le_sum (s := Finset.univ) (fun i _ => coord i)
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun v _ => bound v)
  rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at low
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hi
  have kn : (0:ℝ) < k := by exact_mod_cast hk
  have cn : (0:ℝ) < Fintype.card (Code k) := by exact_mod_cast Fintype.card_pos
  have ans : α*h^2 ≤ M := by
    apply le_of_mul_le_mul_left _ (mul_pos kn cn)
    have both := low.trans hi
    linarith
  refine ⟨ans, ?_⟩
  rintro rfl
  linarith [mul_le_mul_of_nonneg_left ans (sq_nonneg (k : ℝ))]
