import OMAStatements.S_mo_80529
import Mathlib

theorem OMA.notMeroAux80529 : ¬ MeromorphicAt (fun z : ℂ => Complex.exp z⁻¹) 0 := by
  rintro ⟨n, hn⟩
  have hc := hn.continuousAt
  have hcont : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0:ℝ):ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 := hc.tendsto.comp hcont
  have h2 := h1.norm
  have h3 : Filter.Tendsto (fun t : ℝ => ‖((fun z : ℂ => (z - 0) ^ n • Complex.exp z⁻¹) ∘ (fun t : ℝ => (t : ℂ))) t‖)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have := (Real.tendsto_exp_div_pow_atTop n).comp tendsto_inv_nhdsGT_zero
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0:ℝ) < t := ht
    simp only [Function.comp_apply, sub_zero, smul_eq_mul, norm_mul, norm_pow, Complex.norm_exp]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht']
    have : ((t : ℂ)⁻¹).re = t⁻¹ := by
      rw [← Complex.ofReal_inv]; exact Complex.ofReal_re _
    rw [this, inv_pow, div_eq_mul_inv, inv_inv, mul_comm]
  exact not_tendsto_nhds_of_tendsto_atTop h3 _ h2

theorem OMA.solution : type_of% @OMA.S_mo_80529.main := by
  refine ⟨fun z => Complex.exp z⁻¹, fun z => 2 * Complex.exp z⁻¹, ?_, OMA.notMeroAux80529, ?_, ?_, ?_⟩
  · intro z hz
    have ha : AnalyticAt ℂ (fun z : ℂ => Complex.exp z⁻¹) z :=
      analyticAt_cexp.comp (analyticAt_inv hz)
    exact ⟨ha, analyticAt_const.mul ha, Complex.exp_ne_zero _,
      mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)⟩
  · intro h
    obtain ⟨n, hn⟩ := h
    apply OMA.notMeroAux80529
    refine ⟨n, ?_⟩
    have := (analyticAt_const (v := (2⁻¹ : ℂ))).mul hn
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [smul_eq_mul, Pi.mul_apply]
    ring
  · intro h
    obtain ⟨z, hz⟩ := h.exists
    have := Complex.exp_ne_zero z⁻¹
    have h2 : Complex.exp z⁻¹ = 2 * Complex.exp z⁻¹ := hz
    apply this
    linear_combination -h2
  · intro n r _
    unfold OMA.S_mo_80529.moment
    congr 2
    funext z
    rw [logDeriv_const_mul z (2 : ℂ) two_ne_zero]
