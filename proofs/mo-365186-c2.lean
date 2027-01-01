import OMAStatements.S_mo_365186_c2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_365186_c2 Finset

private lemma triMin (a b c : ℝ) : tri 0 0 0 ≤ tri a b c := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (b-a), sq_nonneg (c-a)]

private lemma cellMin (h : Heights) (i j : ℕ) : cell 0 i j ≤ cell h i j :=
  add_le_add (triMin _ _ _) (triMin _ _ _)

private lemma flat {h : Heights} {i j : ℕ} (he : cell 0 i j = cell h i j) :
    h (i+1) j = h i j := by
  change tri 0 0 0 + tri 0 0 0 = _ at he
  unfold cell at he
  have hu := triMin (h (i+1) (j+1)) (h (i+1) j) (h i (j+1))
  have hl := triMin (h i j) (h (i+1) j) (h i (j+1))
  have hsq : tri (h i j) (h (i+1) j) (h i (j+1)) = tri 0 0 0 := by linarith
  simp [tri] at hsq
  have hroot := Real.sq_sqrt (show 0 ≤ 1 + (h (i+1) j - h i j)^2 +
    (h i (j+1) - h i j)^2 by positivity)
  have hval : Real.sqrt (1 + (h (i+1) j - h i j)^2 + (h i (j+1) - h i j)^2) = 1 := by
    linarith
  rw [hval] at hroot
  nlinarith [sq_nonneg (h i (j+1) - h i j)]

private lemma shrink (a b c s t : ℝ) (hst : s ≤ t) (ht : t ≤ 1) :
    tri ((1-t)*a) ((1-t)*b) ((1-t)*c) ≤ tri ((1-s)*a) ((1-s)*b) ((1-s)*c) := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.sqrt_le_sqrt
  have he (x : ℝ) : ((1-t)*x - (1-t)*a)^2 ≤ ((1-s)*x - (1-s)*a)^2 := by
    rw [← mul_sub, ← mul_sub, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr ht) (sub_le_sub_left hst 1) 2) (sq_nonneg _)
  exact add_le_add (add_le_add le_rfl (he b)) (he c)

theorem OMA.solution : type_of% @OMA.S_mo_365186_c2.main := by
  intro n m _ _
  refine ⟨?_, fun _ _ _ => rfl, ?_, ?_⟩
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_const.sub continuous_fst).mul
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
  · intro t
    funext i j
    simp [deform]
  intro h hd
  have row (i : ℕ) (_ : i ∈ range n) :
      ∑ j ∈ range m, cell 0 i j ≤ ∑ j ∈ range m, cell h i j :=
    sum_le_sum fun j _ => cellMin h i j
  refine ⟨sum_le_sum row, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro he
      have heq := (sum_eq_sum_iff_of_le row).mp he
      funext i j
      by_cases hj : j < m
      · by_cases hi : i < n
        · induction i with
          | zero => exact hd 0 j (.inl rfl)
          | succ i ih =>
            have hi' := Nat.lt_of_succ_lt hi
            have hr := heq i (mem_range.mpr hi')
            have hc := (sum_eq_sum_iff_of_le (fun k _ => cellMin h i k)).mp hr
            exact (flat (hc j (mem_range.mpr hj))).trans (ih hi')
        · exact hd i j (.inr (.inl (Nat.le_of_not_gt hi)))
      · exact hd i j (.inr (.inr (.inr (Nat.le_of_not_gt hj))))
    · rintro rfl
      rfl
  · funext i j
    simp [deform]
  · funext i j
    simp [deform]
  · intro t i j hij
    simp [deform, hd i j hij]
  · intro s t _ hst ht
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    exact add_le_add (shrink _ _ _ s t hst ht) (shrink _ _ _ s t hst ht)
