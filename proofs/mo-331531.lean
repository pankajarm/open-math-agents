import OMAStatements.S_mo_331531
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_331531.main := by
  refine ⟨?_, ?_⟩
  · intro a q α β δ γ y _ hy h0
    have hc : ContinuousAt (fun z => (y z).re) 0 :=
      Complex.continuous_re.continuousAt.comp hy.continuousAt
    have hpos : ∀ᶠ z in 𝓝 (0:ℂ), 0 < (y z).re :=
      hc.eventually (lt_mem_nhds (by simp [h0]))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hpos
    exact ⟨r, hr, fun z hz => hball (by simpa [dist_eq_norm] using hz)⟩
  · refine ⟨2, 0, 1, 0, 0, fun z => z⁻¹, ?_, ?_, ?_⟩
    · refine ⟨by norm_num, by norm_num, by norm_num, 1, one_pos, ?_⟩
      intro z _ hz _ _
      have hd : deriv (fun z : ℂ => z⁻¹) = fun x => -(x ^ 2)⁻¹ := deriv_inv'
      have h2 := ((hasDerivAt_pow 2 z).fun_inv (pow_ne_zero 2 hz)).fun_neg
      refine ⟨differentiableAt_inv hz, ?_, ?_⟩
      · rw [hd]; exact h2.differentiableAt
      · rw [hd, h2.deriv]
        push_cast
        norm_num
        field_simp
        ring
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (mul_inv_cancel₀ hz).symm
    · intro r hr
      refine ⟨⟨((r/2 : ℝ) : ℂ), ?_, ?_, ?_⟩, ⟨-((r/2 : ℝ) : ℂ), ?_, ?_, ?_⟩⟩
      · simp [abs_of_pos hr]; positivity
      · simp [abs_of_pos hr]; linarith
      · show 0 < (((r/2 : ℝ) : ℂ)⁻¹).re
        rw [← Complex.ofReal_inv]; simp only [Complex.ofReal_re]; positivity
      · simp [abs_of_pos hr]; positivity
      · simp [abs_of_pos hr]; linarith
      · show ((-((r/2 : ℝ) : ℂ))⁻¹).re < 0
        rw [← Complex.ofReal_neg, ← Complex.ofReal_inv]; simp only [Complex.ofReal_re]
        have : 0 < (r/2)⁻¹ := by positivity
        simpa using this
