import OMAStatements.S_mo_163874
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_163874.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ μ f p B hp hB hfB hi2 hip
    have hp0 : 0 < p := by linarith
    have hpne : p ≠ 0 := ne_of_gt hp0
    have hpt : ∀ x, |f x| ^ p ≤ B ^ (p - 2) * |f x| ^ 2 := by
      intro x
      have h0 : 0 ≤ |f x| := abs_nonneg _
      have : |f x| ^ p = |f x| ^ (p - 2) * |f x| ^ (2:ℝ) := by
        rw [← Real.rpow_add' h0 (by linarith)]
        ring_nf
      rw [this, Real.rpow_two]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0 (hfB x) (by linarith)) (sq_nonneg _)
    have hint : ∫ x, |f x| ^ p ∂μ ≤ B ^ (p - 2) * ∫ x, |f x| ^ 2 ∂μ := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_mono hip (hi2.const_mul _) hpt
    have hI2 : 0 ≤ ∫ x, |f x| ^ 2 ∂μ := MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
    have hIp : 0 ≤ ∫ x, |f x| ^ p ∂μ :=
      MeasureTheory.integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)
    have hBp : 0 ≤ B ^ (p - 2) := Real.rpow_nonneg hB _
    calc (∫ x, |f x| ^ p ∂μ) ^ (1 / p) ≤ (B ^ (p - 2) * ∫ x, |f x| ^ 2 ∂μ) ^ (1 / p) :=
          Real.rpow_le_rpow hIp hint (by positivity)
      _ = (B ^ (p - 2)) ^ (1 / p) * (∫ x, |f x| ^ 2 ∂μ) ^ (1 / p) := Real.mul_rpow hBp hI2
      _ = ((∫ x, |f x| ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ (2 / p) * B ^ (1 - 2 / p) := by
          rw [← Real.rpow_mul hB, ← Real.rpow_mul hI2]
          have e1 : (p - 2) * (1 / p) = 1 - 2 / p := by field_simp
          have e2 : (1 / 2 : ℝ) * (2 / p) = 1 / p := by field_simp
          rw [e1, e2]
          exact mul_comm _ _
  · intro M C t hM hC ht
    have ht0 : 0 ≤ t := by linarith
    have htp : 0 ≤ t ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg ht0 _
    constructor
    · have e1 : (1 - 2 / 3 : ℝ) = 1 / 3 := by norm_num
      have e2 : (-(3 / 2 : ℝ)) * (1 / 3) = -(1 / 2) := by norm_num
      rw [e1, Real.mul_rpow hC htp, ← Real.rpow_mul ht0, e2, mul_assoc]
    · have e3 : (2 / 4 : ℝ) = 1 / 2 := by norm_num
      have e4 : (1 - 2 / 4 : ℝ) = 1 / 2 := by norm_num
      have e5 : (-(3 / 2 : ℝ)) * (1 / 2) = -(3 / 4) := by norm_num
      rw [e4, e3, Real.mul_rpow hC htp, ← Real.rpow_mul ht0, e5, mul_assoc]
  · have hval : ∀ R : ℝ, 1 ≤ R →
        ∫ t in (1 : ℝ)..R, (t ^ (-(3 / 4 : ℝ))) ^ 2 = 2 - 2 * R ^ (-(1 / 2 : ℝ)) := by
      intro R hR
      have hcongr : ∫ t in (1 : ℝ)..R, (t ^ (-(3 / 4 : ℝ))) ^ 2 =
          ∫ t in (1 : ℝ)..R, t ^ (-(3 / 2 : ℝ)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hR] at ht
        have ht0 : 0 ≤ t := by linarith [ht.1]
        show (t ^ (-(3 / 4 : ℝ))) ^ 2 = t ^ (-(3 / 2 : ℝ))
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]
        norm_num
      rw [hcongr, integral_rpow]
      · have e : (-(3 / 2 : ℝ)) + 1 = -(1 / 2) := by norm_num
        rw [e, Real.one_rpow]
        ring
      · right
        refine ⟨by norm_num, ?_⟩
        rw [Set.uIcc_of_le hR]
        intro h
        linarith [h.1]
    refine ⟨hval, ?_⟩
    have hlim : Filter.Tendsto (fun R : ℝ => 2 - 2 * R ^ (-(1 / 2 : ℝ))) Filter.atTop
        (nhds 2) := by
      have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 2)).const_mul 2
      have h2 := h1.const_sub 2
      simpa using h2
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with R hR
    exact (hval R hR).symm
