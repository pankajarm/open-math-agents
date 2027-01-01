import OMAStatements.S_mo_80562_c2
import Mathlib

namespace P1_mo_80562

open Filter Topology Set

theorem frul (x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun p : ℝ × ℝ => ∫ t in p.1..p.2, (Real.exp (-(|x| * t)) - Real.exp (-t)) / t)
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 (Real.log (1 / |x|))) := by
  have hf : Continuous fun u : ℝ => Real.exp (-u) := Real.continuous_exp.comp continuous_neg
  have hL : Tendsto (fun u : ℝ => Real.exp (-u)) (𝓝[>] 0) (𝓝 1) := by
    have := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have hR : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have h := Frullani.tendsto_intervalIntegral (f := fun u : ℝ => Real.exp (-u))
    (hf.locallyIntegrable.locallyIntegrableOn _) (abs_pos.mpr hx) one_pos hL hR
  simp only [smul_eq_mul, one_mul, sub_zero, mul_one] at h
  convert h using 1
  funext p
  congr 1
  funext t
  rw [div_eq_inv_mul]

theorem diverge (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun R : ℝ => ∫ t in ε..R, (Real.exp (-(|(0 : ℝ)| * t)) - Real.exp (-t)) / t)
      atTop atTop := by
  set c : ℝ := 1 - Real.exp (-ε) with hc
  have hc0 : 0 < c := by
    rw [hc, sub_pos]
    rw [Real.exp_lt_one_iff]; linarith
  have hlow : ∀ R, ε ≤ R → c * Real.log (R / ε) ≤
      ∫ t in ε..R, (Real.exp (-(|(0 : ℝ)| * t)) - Real.exp (-t)) / t := by
    intro R hR
    have hR0 : 0 < R := lt_of_lt_of_le hε hR
    have hint1 : IntervalIntegrable (fun t : ℝ => c * t⁻¹) MeasureTheory.volume ε R := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ continuousOn_id
      intro t ht
      rw [uIcc_of_le hR] at ht
      exact (lt_of_lt_of_le hε ht.1).ne'
    have hint2 : IntervalIntegrable (fun t : ℝ => (Real.exp (-(|(0 : ℝ)| * t)) - Real.exp (-t)) / t)
        MeasureTheory.volume ε R := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.div (by fun_prop) continuousOn_id
      intro t ht
      rw [uIcc_of_le hR] at ht
      exact (lt_of_lt_of_le hε ht.1).ne'
    have hval : ∫ t in ε..R, c * t⁻¹ = c * Real.log (R / ε) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hε hR0]
    rw [← hval]
    apply intervalIntegral.integral_mono_on hR hint1 hint2
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hε ht.1
    simp only [abs_zero, zero_mul, neg_zero, Real.exp_zero]
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr ht0.le)
    rw [hc]
    have : Real.exp (-t) ≤ Real.exp (-ε) := Real.exp_le_exp.mpr (by linarith [ht.1])
    linarith
  have hlog : Tendsto (fun R : ℝ => c * Real.log (R / ε)) atTop atTop := by
    apply Tendsto.const_mul_atTop hc0
    exact Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hε)
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨ε, hlow⟩) hlog

end P1_mo_80562

theorem OMA.solution : type_of% @OMA.S_mo_80562_c2.main :=
  ⟨P1_mo_80562.frul, P1_mo_80562.diverge⟩
