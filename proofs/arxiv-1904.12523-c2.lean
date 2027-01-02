import OMAStatements.S_arxiv_1904_12523_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_arxiv_1904_12523_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_12523_c2.main := by
  have wp (i : Nat) : 0 < w i := by unfold w; positivity
  have aux (x t : ℝ) (p : 0 < t) :
      x^2/(t+1)^2 ≤ x^2/t - x^2/(t+1) := by
    have q : 0 < t+1 := by linarith
    field_simp
    <;> nlinarith [sq_nonneg x]
  have est (N : Nat) (u : Nat → ℝ) :
      forcing N u ≤ ∑ i ∈ range N, w i * (u i)^2 := by
    let X (i : Nat) := w i*u i
    let F (i j : Nat) := (X i)^2/(w i+(j:ℝ))
    let D (i j : Nat) := F i j - F i (j+1)
    have row (i : Nat) : (∑ j ∈ range N, D i j) ≤ w i*(u i)^2 := by
      have pp := wp i
      have r : (∑ j ∈ range N, D i j) = F i 0 - F i N := by
        clear pp
        induction N with
        | zero => simp
        | succ n ih => rw [sum_range_succ,ih];unfold D;ring
      rw [r]
      have h : F i 0 = w i*(u i)^2 := by
        simp only [F,X,Nat.cast_zero,add_zero]
        field_simp
      rw [h]
      exact sub_le_self _ (by unfold F;positivity)
    have point (i j : Nat) : (X i)^2/(w i+w j)^2 ≤ D i j := by
      have a := aux (X i) (w i + (j:ℝ)) (by have := wp i; positivity)
      simpa only [D,F,w,Nat.cast_add,Nat.cast_one,add_assoc] using a
    have double : 2*forcing N u ≤
        (∑ i ∈ range N, ∑ j ∈ range N, D i j) +
        (∑ j ∈ range N, ∑ i ∈ range N, D i j) := by
      rw [← sum_add_distrib]
      unfold forcing
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro j _
      change 2*(X i*X j/(w i+w j)^2) ≤ _
      have q := point j i
      rw [add_comm (w j)] at q
      have z := div_le_div_of_nonneg_right
        (show 2*(X i*X j) ≤ (X i)^2+(X j)^2 by nlinarith [sq_nonneg (X i-X j)])
        (sq_nonneg (w i+w j))
      rw [add_div, mul_div_assoc] at z
      exact z.trans (add_le_add (point i j) q)
    have b := sum_le_sum (s := range N) (fun i _ => row i)
    rw [sum_comm (f := fun j i => D i j)] at double
    linarith only [double,b]
  refine ⟨est,?_⟩
  intro N u L E τ p energy step n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := est N (fun i => w i * u n i)
    have e : (∑ i ∈ range N, w i*(w i * u n i)^2) ≤ E := by
      apply le_trans _ (energy n)
      apply sum_le_sum
      intro i _
      exact le_of_eq (by ring)
    have y := mul_le_mul_of_nonneg_left (h.trans e) p
    rw [Nat.cast_succ]
    linarith only [ih,step n,y]
