import OMAStatements.S_mo_449249
import Mathlib
-- Credit: @pankajarm

open Real MeasureTheory Set

theorem x207_sqrt_bd (s : ℝ) (hs : 0 < s) : s ^ 2 ≤ √(2 * π * s ^ 3) * (s + 1) := by
  have h1 : √(s ^ 3) ≤ √(2 * π * s ^ 3) := by
    apply Real.sqrt_le_sqrt
    have : (1 : ℝ) ≤ 2 * π := by linarith [pi_gt_three]
    have : 0 < s ^ 3 := by positivity
    nlinarith
  rcases le_total 1 s with h | h
  · have h2 : s ≤ √(s ^ 3) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    nlinarith
  · have h2 : s ^ 2 ≤ √(s ^ 3) := by
      apply Real.le_sqrt_of_sq_le
      have : s ^ 4 ≤ s ^ 3 := by
        have : 0 ≤ s ^ 3 := by positivity
        nlinarith
      nlinarith
    nlinarith

theorem x207_exp_a (s : ℝ) (hs : 0 < s) :
    exp (-(8 + s) ^ 2 / (2 * s)) ≤ exp (-(32 / s)) * exp (-(s / 2)) := by
  rw [← exp_add]
  apply exp_le_exp.mpr
  have e : -(8 + s) ^ 2 / (2 * s) = -(32 / s) + -(s / 2) - 8 := by
    field_simp; ring
  rw [e]; linarith

theorem x207_exp_b (s : ℝ) (hs : 0 < s) : exp (-(32 / s)) ≤ s ^ 2 / 512 := by
  have hy : 0 ≤ 32 / s := by positivity
  have hq := quadratic_le_exp_of_nonneg hy
  rw [exp_neg]
  have hpos : 0 < exp (32 / s) := exp_pos _
  rw [inv_le_iff_one_le_mul₀ hpos]
  have : (32 / s) ^ 2 / 2 * (s ^ 2 / 512) = 1 := by field_simp; norm_num
  nlinarith

theorem x207_exp_c (s : ℝ) (hs : 0 < s) : (s + 1) * exp (-(s / 2)) ≤ 4 * exp ((-1 / 4) * s) := by
  have h1 := add_one_le_exp (s / 4)
  have e : exp (-(s / 2)) = exp ((-1 / 4) * s) * exp ((-1 / 4) * s) := by
    rw [← exp_add]; ring_nf
  rw [e]
  have e2 : exp ((-1 / 4) * s) * exp (s / 4) = 1 := by rw [← exp_add]; ring_nf; simp
  have hp : 0 < exp ((-1 / 4) * s) := exp_pos _
  nlinarith

theorem x207_pt (s : ℝ) (hs : 0 < s) :
    8 * exp (-(8 + s) ^ 2 / (2 * s)) / √(2 * π * s ^ 3) ≤ exp ((-1 / 4) * s) / 16 := by
  have hS : 0 < √(2 * π * s ^ 3) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_iff₀ hS]
  have ha := x207_exp_a s hs
  have hb := x207_exp_b s hs
  have hc := x207_exp_c s hs
  have hd := x207_sqrt_bd s hs
  have p1 : 0 < exp (-(32 / s)) := exp_pos _
  have p2 : 0 < exp (-(s / 2)) := exp_pos _
  have p3 : 0 < exp ((-1 / 4) * s) := exp_pos _
  -- 8 E ≤ 8 * (s^2/512) * exp(-s/2) = s^2 exp(-s/2) / 64
  have k1 : 8 * exp (-(8 + s) ^ 2 / (2 * s)) ≤ s ^ 2 * exp (-(s / 2)) / 64 := by
    have : exp (-(32 / s)) * exp (-(s / 2)) ≤ s ^ 2 / 512 * exp (-(s / 2)) :=
      mul_le_mul_of_nonneg_right hb p2.le
    linarith
  -- s^2 exp(-s/2) ≤ √ * (s+1) exp(-s/2) ≤ √ * 4 exp(-s/4)
  have k2 : s ^ 2 * exp (-(s / 2)) ≤ √(2 * π * s ^ 3) * ((s + 1) * exp (-(s / 2))) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hd p2.le
  have k3 : √(2 * π * s ^ 3) * ((s + 1) * exp (-(s / 2))) ≤
      √(2 * π * s ^ 3) * (4 * exp ((-1 / 4) * s)) :=
    mul_le_mul_of_nonneg_left hc hS.le
  nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449249.main) := by
  intro h
  have h8 := h 8 (by norm_num)
  by_cases hi : Integrable (fun s : ℝ => 8 * exp (-(8 + s) ^ 2 / (2 * s)) / √(2 * π * s ^ 3))
      (volume.restrict (Ioi 0))
  · have hg : IntegrableOn (fun s : ℝ => exp ((-1 / 4) * s) / 16) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num) 0).div_const 16
    have hle := setIntegral_mono_on hi hg measurableSet_Ioi (fun s hs => x207_pt s hs)
    rw [integral_div, integral_exp_mul_Ioi (by norm_num) 0, h8] at hle
    norm_num at hle
  · rw [integral_undef hi] at h8
    norm_num at h8
