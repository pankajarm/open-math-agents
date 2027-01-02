import OMAStatements.S_arxiv_2409_03613_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2409_03613_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_03613_c2.main := by
  intro J _ e h x
  let U := jet e h x
  have adj (f g : J → ℝ) : cov (D e h f) g = -cov f (D e h g) := by
    have l : (∑ i, f (e i) * g i) = ∑ i, f i * g (e.symm i) :=
      Fintype.sum_equiv e _ _ (fun i => by simp)
    have r : (∑ i, f (e.symm i) * g i) = ∑ i, f i * g (e i) :=
      Fintype.sum_equiv e.symm _ _ (fun i => by simp)
    unfold cov D
    have a (i : J) : h * (f (e i) - f (e.symm i)) * g i =
        h * (f (e i)*g i - f (e.symm i)*g i) := by ring
    have b (i : J) : f i * (h * (g (e i) - g (e.symm i))) =
        h * (f i*g (e i) - f i*g (e.symm i)) := by ring
    simp_rw [a, b, ← mul_sum, sum_sub_distrib]
    rw [l,r]
    ring
  have transfer (n m : Nat) : cov (U n) (U m) = (-1)^n * cov x (U (n+m)) := by
    induction n generalizing m with
    | zero => simp [U,jet]
    | succ n ih =>
      change cov (D e h (U n)) (U m) = _
      rw [adj]
      change -cov (U n) (U (m+1)) = _
      rw [ih, show n+1+m=n+(m+1) by omega, pow_succ]
      ring
  refine ⟨?_, transfer, ?_⟩
  · intro n
    change (∑ i, h*(U n (e i)-U n (e.symm i))) = 0
    rw [← mul_sum, sum_sub_distrib, Equiv.sum_comp e, Equiv.sum_comp e.symm, sub_self, mul_zero]
  · intro n
    rw [two_mul, ← transfer]
    simp [cov,pow_two,U]
