import OMAStatements.S_arxiv_2006_07189_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2006_07189_c2

set_option maxHeartbeats 700000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_07189_c2.main := by
  intro I _ w f J R S hj hr hs sq hw area mass E
  let L := ∑ i, w i * (f i)^2
  have rpos := pow_pos hr 2
  have variance : J^2 ≤ R^2*L := by
    have h : 0 ≤ ∑ i, w i * (R^2 * f i - J)^2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    have e (i : I) : w i * (R^2 * f i - J)^2 =
        R^4 * (w i * (f i)^2) - (2*R^2*J) * (w i * f i) + J^2*w i := by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, area, mass] at h
    apply le_of_mul_le_mul_left _ rpos
    unfold L
    linarith
  have lower : R^4 + S^2 ≤ R^2*E := by
    change _ ≤ R^2*(R^2 + J^3*L)
    linarith [mul_le_mul_of_nonneg_left variance (pow_pos hj 3).le]
  refine ⟨?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ rpos
    linarith [sq_nonneg (R^2-S)]
  · intro eq
    rw [eq] at lower
    have e : (R^2-S)^2 = 0 := by linarith [sq_nonneg (R^2-S)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp e)
  · intro K h
    have hi := mul_le_mul_of_nonneg_left h rpos.le
    constructor
    · apply le_of_mul_le_mul_left _ hs
      linarith [sq_nonneg (R^2)]
    · apply le_of_mul_le_mul_left _ rpos
      linarith [sq_nonneg S]
