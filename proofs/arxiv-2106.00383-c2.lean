import OMAStatements.S_arxiv_2106_00383_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic

open OMA.S_arxiv_2106_00383_c2

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_00383_c2.main := by
  intro X _ ρ v F A I P Q c δ E _ low init control vel trace hit diss localEst gap
  have major (t : ℝ) (ht : 0 ≤ t) : A t ≤ E t := by
    change A t ≤ 2*A t + I t
    linarith [(abs_le.mp (control t ht)).1]
  have flux (s t : ℝ) : (∑ i, v i * F s t i) = 0 := by
    have h := Equiv.sum_comp ρ (fun i => v i * F s t i)
    simp only [vel, trace, neg_mul, Finset.sum_neg_distrib] at h
    linarith
  have close (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
      (small : ∀ r, s ≤ r → r ≤ t → A r ≤ δ^2) :
      E t+P s t+Q s t ≤ E s := by
    obtain ⟨h₁,h₂⟩ := localEst s t hs hst small
    rw [flux] at h₁
    obtain ⟨p,q⟩ := diss s t hs hst
    have h := mul_le_mul_of_nonneg_right low (add_nonneg p q)
    change 2*A t+I t+P s t+Q s t ≤ 2*A s+I s
    linarith
  have small (t : ℝ) (ht : 0 ≤ t) : A t < δ^2 := by
    apply lt_of_le_of_lt (major t ht)
    apply lt_of_not_ge
    intro bad
    obtain ⟨u,hu,eq,past⟩ := hit ⟨t,ht,bad⟩
    have h := close 0 u le_rfl hu fun r hr ru => (major r hr).trans (past r hr ru)
    obtain ⟨p,q⟩ := diss 0 u le_rfl hu
    linarith
  have bound (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      E t+P s t+Q s t ≤ E s :=
    close s t hs hst fun r hr _ => (small r (hs.trans hr)).le
  refine ⟨small, bound, ?_⟩
  intro n
  apply le_trans (mul_le_mul_of_nonneg_left (major n (Nat.cast_nonneg n))
    (show (0:ℝ) ≤ 2^n by exact pow_nonneg (by linarith) n))
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have st : (n:ℝ) ≤ n+1 := by linarith
    have lower := gap n (n+1) (E (n+1)) hs st (by
      intro r nr rt
      obtain ⟨p,q⟩ := diss r _ (hs.trans nr) rt
      linarith [bound r _ (hs.trans nr) rt])
    have half : 2 * E (n+1) ≤ E n := by linarith [bound n _ hs st]
    rw [Nat.cast_succ, pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left half (pow_nonneg (by linarith : (0:ℝ) ≤ 2) n)).trans ih
