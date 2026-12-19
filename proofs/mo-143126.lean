import OMAStatements.S_mo_143126
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_143126_pf
open OMA.S_mo_143126 Filter
open scoped Topology

theorem pos_den (σ x : ℝ) : 0 < 1 + x ^ 2 * σ ^ 2 := by positivity

theorem num_cont (α β σ L : ℝ) : Continuous (fun x => (numerator α β σ L x).re) := by
  unfold numerator
  apply Complex.continuous_re.comp
  apply Continuous.div
  · apply Complex.continuous_exp.comp
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x; exact_mod_cast (pos_den σ x).ne'
  · apply Complex.continuous_ofReal.comp
    exact Continuous.rpow_const (by fun_prop) (fun x => Or.inl (pos_den σ x).ne')
  · intro x
    exact_mod_cast (Real.rpow_pos_of_pos (pos_den σ x) L).ne'

theorem num_zero (α β σ L : ℝ) : (numerator α β σ L 0).re = Real.exp α := by
  simp [numerator]
  rw [← Complex.ofReal_exp, Complex.ofReal_re]

theorem sol : ∀ α β σ L : ℝ, 0 < σ →
    ∃ δ : ℝ, 0 < δ ∧
      Tendsto (fun ε : ℝ ↦ ∫ x in ε..δ, (integrand α β σ L x).re) (𝓝[>] 0) atTop := by
  intro α β σ L _
  set c := Real.exp α / 2 with hc
  have cpos : 0 < c := by positivity
  have hev : ∀ᶠ x in 𝓝 (0:ℝ), c < (numerator α β σ L x).re := by
    have := (num_cont α β σ L).continuousAt (x := 0)
    apply this.eventually (lt_mem_nhds _)
    show c < (numerator α β σ L 0).re
    rw [num_zero]; linarith [Real.exp_pos α]
  obtain ⟨δ, δpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ / 2, by positivity, ?_⟩
  have key : ∀ x, 0 < x → x ≤ δ / 2 → c / x ≤ (integrand α β σ L x).re := by
    intro x hx hxd
    have : c < (numerator α β σ L x).re := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hx]; linarith)
    simp only [integrand, Complex.div_ofReal_re]
    exact div_le_div_of_nonneg_right this.le hx.le
  have hlow : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      c * Real.log ((δ/2) / ε) ≤ ∫ x in ε..δ/2, (integrand α β σ L x).re := by
    have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < δ / 2 := by
      apply nhdsWithin_le_nhds
      exact Iio_mem_nhds (by positivity)
    filter_upwards [this, self_mem_nhdsWithin] with ε hε hε0
    have hε0' : (0:ℝ) < ε := hε0
    rw [← integral_inv_of_pos hε0' (by positivity), ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hε.le
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ continuousOn_id
      intro x hx; rw [Set.uIcc_of_le hε.le] at hx; exact (lt_of_lt_of_le hε0' hx.1).ne'
    · apply ContinuousOn.intervalIntegrable
      have : ∀ x, (integrand α β σ L x).re = (numerator α β σ L x).re / x := by
        intro x; simp only [integrand, Complex.div_ofReal_re]
      simp_rw [this]
      apply ContinuousOn.div (num_cont α β σ L).continuousOn continuousOn_id
      intro x hx; rw [Set.uIcc_of_le hε.le] at hx; exact (lt_of_lt_of_le hε0' hx.1).ne'
    · intro x hx
      have := key x (lt_of_lt_of_le hε0' hx.1) hx.2
      simpa [div_eq_mul_inv] using this
  apply tendsto_atTop_mono' _ hlow
  apply Tendsto.const_mul_atTop cpos
  have h1 : Tendsto (fun ε : ℝ => Real.log (δ/2) - Real.log ε) (𝓝[>] 0) atTop := by
    apply tendsto_atTop_add_const_left
    exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  apply h1.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0:ℝ) < ε := hε
  rw [Real.log_div (by positivity) hε'.ne']

end OMA.S_mo_143126_pf

theorem OMA.solution : type_of% @OMA.S_mo_143126.main := OMA.S_mo_143126_pf.sol
