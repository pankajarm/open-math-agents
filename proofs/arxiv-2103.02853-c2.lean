import OMAStatements.S_arxiv_2103_02853_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_arxiv_2103_02853_c2

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_02853_c2.main := by
  intro I _ w z h f g N m p s κ hm _ _ hs var skew hw norm mom stein dg u defect
  let D := fun i => (z i ^ 2 - 1 - κ*z i)*g i
  have kernel (i : I) : u i*(1-u i)/s^2 = m+1-z i^2+κ*z i := by
    rw [div_eq_iff (pow_pos hs 2).ne']
    unfold u
    linear_combination -var - s*z i*skew
  have eq : m*(avg w h-N) = avg w D + defect := by
    unfold defect avg
    rw [show N = ∑ i, w i*N by rw [← Finset.sum_mul, norm, one_mul],
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    -- The substitution for N does not change the summands defining the defect.
    apply Finset.sum_congr rfl
    intro i _
    simp only [kernel i]
    unfold D
    linear_combination m*w i*stein i
  have pt (i : I) : |D i| ≤ (2+|κ|)*(1+(z i)^2) := by
    have q : 2*|z i| ≤ 1+(z i)^2 := by nlinarith [sq_nonneg (|z i|-1), sq_abs (z i)]
    have r : |z i^2 - 1 - κ*z i| ≤ (1+z i^2)+|κ| * |z i| := by
      have h1 := abs_sub (z i^2) 1
      rw [abs_of_nonneg (sq_nonneg (z i)), abs_one] at h1
      have h2 := abs_sub (z i^2-1) (κ*z i)
      rw [abs_mul] at h2
      linarith
    unfold D
    rw [abs_mul]
    have h3 := mul_le_mul_of_nonneg_left (dg i) (abs_nonneg (z i^2-1-κ*z i))
    nlinarith [mul_le_mul_of_nonneg_left q (abs_nonneg κ)]
  have sum : |avg w D| ≤ 4+2*|κ| := by
    unfold avg at mom ⊢
    calc
      _ ≤ ∑ i, |w i * D i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (2+|κ|)*(w i+w i*(z i)^2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (hw i)]
        linarith [mul_le_mul_of_nonneg_left (pt i) (hw i)]
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, norm, mom]; ring
  rw [← abs_of_pos hm, ← abs_mul, eq]
  exact (abs_add_le _ _).trans (add_le_add_left sum _)
