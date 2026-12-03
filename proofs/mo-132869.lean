import OMAStatements.S_mo_132869
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_132869.main := by
  have hpi := Real.pi_gt_three
  constructor
  · intro h
    have h1 : ¬ Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
      have e : (fun n : ℕ => 1 / ((n : ℝ) + 1)) = fun n : ℕ => (fun m : ℕ => 1 / (m : ℝ)) (n + 1) := by
        ext n; push_cast; rfl
      rw [e]
      exact fun hs => Real.not_summable_one_div_natCast ((summable_nat_add_iff (f := fun m : ℕ => 1 / (m : ℝ)) 1).mp hs)
    apply h1
    have hle : ∀ n : ℕ, (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1)) ≤ 1 / Real.sqrt (1 + (Real.pi * n) ^ 2) := by
      intro n
      have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      have hs : Real.sqrt (1 + (Real.pi * n) ^ 2) ≤ 4 * ((n : ℝ) + 1) := by
        rw [Real.sqrt_le_left (by positivity)]
        have : Real.pi < 4 := Real.pi_lt_four
        have hp : (Real.pi * n) ^ 2 ≤ 16 * (n : ℝ) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos]) (sq_nonneg _)
        nlinarith
      have hpos : 0 < Real.sqrt (1 + (Real.pi * n) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) hpos]
      linarith
    have h4 : Summable (fun n : ℕ => (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1))) :=
      Summable.of_nonneg_of_le (fun n => by positivity) hle h
    have h5 := h4.mul_left 4
    refine h5.congr fun n => ?_
    ring
  · have h : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
      have e : (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) = fun n : ℕ => (fun m : ℕ => 1 / (m : ℝ) ^ 2) (n + 1) := by
        ext n; push_cast; rfl
      rw [e]
      exact (summable_nat_add_iff (f := fun m : ℕ => 1 / (m : ℝ) ^ 2) 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
    have h2 := h.mul_left 2
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h2
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hp : (n : ℝ) ^ 2 ≤ (Real.pi * n) ^ 2 := by
      rw [mul_pow]
      have : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
      nlinarith [sq_nonneg (n : ℝ)]
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
