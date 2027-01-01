import OMAStatements.S_mo_219163_c2
import Mathlib

namespace MO219163C2

open Real

lemma y_bounds : (0.763142828368 : ℝ) < ((2 : ℝ) / 3) ^ ((2 : ℝ) / 3) ∧
    ((2 : ℝ) / 3) ^ ((2 : ℝ) / 3) < 0.763142828369 := by
  set y := ((2 : ℝ) / 3) ^ ((2 : ℝ) / 3) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg (by norm_num) _
  have hcube : y ^ 3 = 4 / 9 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  constructor
  · by_contra h
    push Not at h
    have := pow_le_pow_left₀ hy0 h 3
    rw [hcube] at this
    norm_num at this
  · by_contra h
    push Not at h
    have := pow_le_pow_left₀ (by norm_num) h 3
    rw [hcube] at this
    norm_num at this

lemma log_bounds : (3.2241714265 : ℝ) < Real.log (8 * π) ∧ Real.log (8 * π) < 3.2241714285 := by
  set x0 : ℝ := 0.2146018366 with hx0
  have hpi1 := Real.pi_gt_d20
  have hpi2 := Real.pi_lt_d20
  have hq : 0 < 4 * (1 - x0) := by norm_num [hx0]
  have hratio_pos : 0 < π / (4 * (1 - x0)) := div_pos Real.pi_pos hq
  have he : Real.log (8 * π) = 5 * Real.log 2 + Real.log (1 - x0) + Real.log (π / (4 * (1 - x0))) := by
    have h8 : 8 * π = 2 ^ 5 * (1 - x0) * (π / (4 * (1 - x0))) := by
      field_simp
      ring
    rw [h8, Real.log_mul (by positivity) hratio_pos.ne', Real.log_mul (by positivity) (by norm_num [hx0]),
      Real.log_pow]
    push_cast; ring
  -- the small correction log(π / q)
  have hr1 : Real.log (π / (4 * (1 - x0))) < 0 := by
    apply Real.log_neg hratio_pos
    rw [div_lt_one hq]; norm_num [hx0]; linarith
  have hr2 : -(1 / 10 ^ 11 : ℝ) < Real.log (π / (4 * (1 - x0))) := by
    have h := Real.one_sub_inv_le_log_of_pos hratio_pos
    rw [inv_div] at h
    have : 1 - 4 * (1 - x0) / π > -(1 / 10 ^ 11 : ℝ) := by
      rw [gt_iff_lt, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ Real.pi_pos]
      norm_num [hx0]; linarith
    linarith
  -- series for log (1 - x0)
  have hS := Real.abs_log_sub_add_sum_range_le (show |x0| < 1 by rw [hx0]; norm_num [abs_of_pos]) 15
  rw [hx0] at hS
  norm_num [Finset.sum_range_succ, abs_of_pos] at hS
  have hS' := abs_le.mp hS
  have h2 := Real.log_two_near_10
  have h2' := abs_le.mp h2
  rw [he]
  constructor <;> nlinarith [hS'.1, hS'.2, h2'.1, h2'.2, hr1, hr2]

end MO219163C2

theorem OMA.solution : type_of% @OMA.S_mo_219163_c2.main := by
  obtain ⟨hy1, hy2⟩ := MO219163C2.y_bounds
  obtain ⟨hl1, hl2⟩ := MO219163C2.log_bounds
  have hpi1 := Real.pi_gt_d20
  have hpi2 := Real.pi_lt_d20
  set y := ((2 : ℝ) / 3) ^ ((2 : ℝ) / 3)
  set L := Real.log (8 * Real.pi)
  have hB1 : (3.14159265358979323846 : ℝ) * (2 * 0.763142828368 - 1 / 2) ≤ Real.pi * (2 * y - 1 / 2) :=
    mul_le_mul hpi1.le (by linarith) (by norm_num) Real.pi_pos.le
  have hB2 : Real.pi * (2 * y - 1 / 2) ≤ (3.14159265358979323847 : ℝ) * (2 * 0.763142828369 - 1 / 2) :=
    mul_le_mul hpi2.le (by linarith) (by linarith) (by norm_num)
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [abs_of_neg (by nlinarith), abs_of_neg (by nlinarith)]
  nlinarith
