import OMAStatements.S_mo_249950_c2
import Mathlib

namespace P249950
open OMA.S_mo_249950_c2 Filter Topology

lemma an_sqrt : AnalyticAt ℝ (fun t : ℝ => √(1 + 4 * t)) 0 := by
  refine ContDiffAt.analyticAt (ContDiffAt.sqrt (by fun_prop) (by norm_num))

lemma an_a : AnalyticAt ℝ a 0 := by
  unfold a
  exact AnalyticAt.div (by fun_prop) an_sqrt (by norm_num)

lemma an_b : AnalyticAt ℝ b 0 := by
  have h1 : AnalyticAt ℝ (fun t : ℝ => (1 + √(1 + 4 * t)) / 2) 0 :=
    (analyticAt_const.add an_sqrt).div analyticAt_const (by norm_num)
  exact ((analyticAt_const.mul an_a).mul (h1.log (by norm_num))).sub analyticAt_const

lemma a0 : a 0 = 1 := by simp [a]
lemma b0 : b 0 = -1 := by norm_num [b]

lemma alg {A B : ℝ} (hA : 0 < A) (hB : 0 < B) : (A + B)⁻¹ * (1 / A - -1 / B) = 1 / (A * B) := by
  have : A + B ≠ 0 := by positivity
  field_simp
  ring

/-- the basic integral -/
lemma basic (t : ℝ) (ht : 0 < t) :
    ∫ x in (0 : ℝ)..1, 1 / (t + x * (1 - x)) =
      2 / √(1 + 4 * t) * (2 * Real.log ((1 + √(1 + 4 * t)) / 2) - Real.log t) := by
  set r := √(1 + 4 * t) with hr
  have hr2 : r ^ 2 = 1 + 4 * t := Real.sq_sqrt (by linarith)
  have hr1 : 1 < r := by
    rw [hr]; exact Real.lt_sqrt_of_sq_lt (by linarith)
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun x : ℝ => r⁻¹ * (Real.log (x + (r - 1) / 2) - Real.log ((1 + r) / 2 - x))) (1 / (t + x * (1 - x))) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have p1 : 0 < x + (r - 1) / 2 := by linarith [hx.1]
    have p2 : 0 < (1 + r) / 2 - x := by linarith [hx.2]
    have h1 := ((hasDerivAt_id x).add_const ((r - 1) / 2)).log p1.ne'
    have h2 := ((hasDerivAt_id x).const_sub ((1 + r) / 2)).log p2.ne'
    refine ((h1.sub h2).const_mul r⁻¹).congr_deriv ?_
    have e : t + x * (1 - x) = (x + (r - 1) / 2) * ((1 + r) / 2 - x) := by linear_combination (-1 / 4) * hr2
    have h3 := alg p1 p2
    rw [show x + (r - 1) / 2 + ((1 + r) / 2 - x) = r by ring] at h3
    rw [e]
    exact h3
  have hpos : ∀ x ∈ Set.uIcc (0 : ℝ) 1, t + x * (1 - x) ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_const (by fun_prop) hpos))]
  have e1 : (1 : ℝ) + (r - 1) / 2 = (1 + r) / 2 := by ring
  have e2 : (1 + r) / 2 - 1 = (r - 1) / 2 := by ring
  have hl : Real.log t = Real.log ((1 + r) / 2) + Real.log ((r - 1) / 2) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    congr 1; linear_combination (-1 / 4) * hr2
  rw [e1, e2, zero_add, sub_zero, hl]
  ring

lemma formula (m Q : ℝ) (hm : 0 < m) (hQ : 0 < Q) :
    fIR m Q = a (m ^ 2 / Q ^ 2) * Real.log (Q ^ 2 / m ^ 2) + b (m ^ 2 / Q ^ 2) := by
  have ht : 0 < m ^ 2 / Q ^ 2 := by positivity
  have h : ∀ x : ℝ, (m ^ 2 + Q ^ 2 / 2) / (m ^ 2 + Q ^ 2 * (x * (1 - x))) =
      (m ^ 2 / Q ^ 2 + 1 / 2) * (1 / (m ^ 2 / Q ^ 2 + x * (1 - x))) := by
    intro x
    have e1 : m ^ 2 + Q ^ 2 / 2 = Q ^ 2 * (m ^ 2 / Q ^ 2 + 1 / 2) := by field_simp
    have e2 : m ^ 2 + Q ^ 2 * (x * (1 - x)) = Q ^ 2 * (m ^ 2 / Q ^ 2 + x * (1 - x)) := by field_simp
    rw [e1, e2, mul_div_mul_left _ _ (by positivity), mul_one_div]
  unfold fIR
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, basic _ ht]
  have hl : Real.log (Q ^ 2 / m ^ 2) = -Real.log (m ^ 2 / Q ^ 2) := by
    rw [← Real.log_inv, inv_div]
  rw [hl]
  unfold b a
  ring

/-- `(a(t) - 1) log t → 0` -/
lemma alog : Tendsto (fun t => (a t - 1) * Real.log t) (𝓝[>] 0) (𝓝 0) := by
  have hO : (fun t => a t - 1) =O[𝓝[>] 0] (fun t : ℝ => t) := by
    have := an_a.differentiableAt.isBigO_sub
    simpa [a0] using this.mono nhdsWithin_le_nhds
  have h' : Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
  exact (hO.mul (Asymptotics.isBigO_refl _ _)).trans_tendsto h'

end P249950

open P249950 OMA.S_mo_249950_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_249950_c2.main := by
  refine ⟨an_a, an_b, a0, b0, formula, fun Q hQ => ?_⟩
  have ht : Tendsto (fun m : ℝ => m ^ 2 / Q ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun m : ℝ => m ^ 2 / Q ^ 2 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with m hm
      have : 0 < m := hm
      exact Set.mem_Ioi.2 (div_pos (pow_pos this 2) (pow_pos hQ 2))
  have h1 := (alog.comp ht).neg
  have h2 := (an_b.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp ht
  rw [b0] at h2
  have h3 := h1.add h2
  rw [neg_zero, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  have hl : Real.log (Q ^ 2 / m ^ 2) = -Real.log (m ^ 2 / Q ^ 2) := by
    rw [← Real.log_inv, inv_div]
  simp only [Function.comp]
  rw [formula m Q hm hQ, hl]
  ring
