import OMAStatements.S_arxiv_2002_01884
import Mathlib

namespace OMA.P265A

open MeasureTheory ProbabilityTheory Set Real

theorem gamma_succ_le (α : ℝ) (h0 : 0 < α) (h1 : α ≤ 1) : Gamma (α + 1) ≤ 1 := by
  have h := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) (show 0 ≤ 1 - α by linarith) h0.le (by ring)
  simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at h
  have e : (1 - α) * 1 + α * 2 = α + 1 := by ring
  rw [e] at h
  linarith

theorem cdf_lb (α s : ℝ) (h0 : 0 < α) (h1 : α ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s ^ α - α * s ^ (α + 1) / (α + 1) ≤ (gammaMeasure α 1).real (Iic s) := by
  have := isProbabilityMeasure_gammaMeasure h0 one_pos
  set g : ℝ → ℝ := fun x => α * x ^ (α - 1) - α * x ^ α with hg
  have hi1 : IntervalIntegrable (fun x : ℝ => x ^ (α - 1)) volume 0 s :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi2 : IntervalIntegrable (fun x : ℝ => x ^ α) volume 0 s :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hgi : IntervalIntegrable g volume 0 s := (hi1.const_mul α).sub (hi2.const_mul α)
  have hint : ∫ x in (0)..s, g x = s ^ α - α * s ^ (α + 1) / (α + 1) := by
    rw [hg, intervalIntegral.integral_sub (hi1.const_mul α) (hi2.const_mul α),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith))]
    have e1 : α - 1 + 1 = α := by ring
    rw [e1, Real.zero_rpow h0.ne', Real.zero_rpow (by linarith)]
    field_simp
    ring
  have hnn : ∀ x ∈ Ioc (0 : ℝ) s, 0 ≤ g x ∧ g x ≤ gammaPDFReal α 1 x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := le_trans hx.2 hs1
    have hP : 0 < x ^ (α - 1) := Real.rpow_pos_of_pos hx0 _
    have hxa : x ^ α = x ^ (α - 1) * x := by
      rw [Real.rpow_sub_one hx0.ne']
      field_simp
    have hgx : g x = α * x ^ (α - 1) * (1 - x) := by
      rw [hg]; dsimp only; rw [hxa]; ring
    have hG : 0 < Gamma α := Real.Gamma_pos_of_pos h0
    have hGa : Gamma (α + 1) = α * Gamma α := Real.Gamma_add_one h0.ne'
    have hle1 := gamma_succ_le α h0 h1
    have hαG : α ≤ 1 / Gamma α := by
      rw [le_div_iff₀ hG]; nlinarith
    have hexp : 1 - x ≤ Real.exp (-x) := by
      have := Real.add_one_le_exp (-x); linarith
    constructor
    · rw [hgx]; apply mul_nonneg (mul_nonneg h0.le hP.le); linarith
    · rw [hgx, gammaPDFReal, if_pos hx0.le, Real.one_rpow, one_mul]
      have : α * x ^ (α - 1) * (1 - x) ≤ 1 / Gamma α * x ^ (α - 1) * (1 - x) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact mul_le_mul_of_nonneg_right hαG hP.le
      refine le_trans this ?_
      apply mul_le_mul_of_nonneg_left hexp
      exact mul_nonneg (by positivity) hP.le
  have hlin : ENNReal.ofReal (∫ x in (0)..s, g x) ≤ gammaMeasure α 1 (Iic s) := by
    rw [intervalIntegral.integral_of_le hs0,
      ofReal_integral_eq_lintegral_ofReal hgi.1
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun x hx => (hnn x hx).1))),
      gammaMeasure, withDensity_apply _ measurableSet_Iic]
    refine le_trans ?_ (lintegral_mono_set (Ioc_subset_Iic_self (a := 0)))
    refine setLIntegral_mono' measurableSet_Ioc (fun x hx => ?_)
    exact ENNReal.ofReal_le_ofReal (hnn x hx).2
  rw [hint] at hlin
  rw [measureReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hlin

theorem prod_lb (α a b s t : ℝ) (h0 : 0 < α) (ha : 0 < a) (hb : 0 < b) :
    (gammaMeasure α 1).real (Iic s) * (gammaMeasure α 1).real (Iic t) ≤
      (OMA.S_arxiv_2002_01884.linearGamma α a b).real (Iic (a * s + b * t)) := by
  have := isProbabilityMeasure_gammaMeasure h0 one_pos
  unfold OMA.S_arxiv_2002_01884.linearGamma
  have hm : Measurable (fun p : ℝ × ℝ => a * p.1 + b * p.2) := by fun_prop
  rw [measureReal_def, measureReal_def, measureReal_def, Measure.map_apply hm measurableSet_Iic,
    ← ENNReal.toReal_mul, ← Measure.prod_prod]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  rintro ⟨p1, p2⟩ ⟨h1, h2⟩
  simp only [mem_Iic, mem_preimage] at h1 h2 ⊢
  have := mul_le_mul_of_nonneg_left h1 ha.le
  have := mul_le_mul_of_nonneg_left h2 hb.le
  linarith

end OMA.P265A

open MeasureTheory ProbabilityTheory Set Real OMA.P265A in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2002_01884.main) := by
  intro h
  obtain ⟨-, h2⟩ := h
  set c : ℝ := 1 + 1 / 10 ^ 9 with hc
  have hc1 : 1 < c := by rw [hc]; norm_num
  have h3 := (h2 (-19 / 40) 1 (by norm_num) one_pos).2 c hc1
  dsimp only at h3
  obtain ⟨-, -, -, h4, -⟩ := h3
  have hk : (2 * (-19 / 40 : ℝ) + 1) = 1 / 20 := by norm_num
  have hex : Real.exp (-Real.log 2 / (1 / 20)) = 1 / 2 ^ 20 := by
    have : -Real.log 2 / (1 / 20) = -(((20 : ℕ) : ℝ) * Real.log 2) := by push_cast; ring
    rw [this, Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos]
    norm_num
  rw [hk, hex] at h4
  set t : ℝ := 1 / 2 ^ 26 with ht
  set a : ℝ := 1 * (c - 1) / c with ha
  set b : ℝ := 1 * (c + 1) / c with hb
  have ha0 : 0 < a := by rw [ha, hc]; norm_num
  have hb0 : 0 < b := by rw [hb, hc]; norm_num
  have hx0 : a * 1 + b * t < 1 / 20 * 1 * (1 / 2 ^ 20) := by
    rw [ha, hb, hc, ht]; norm_num
  have hα : (-19 / 40 : ℝ) + 1 / 2 = 1 / 40 := by norm_num
  have hG1 := cdf_lb (1 / 40) 1 (by norm_num) (by norm_num) zero_le_one le_rfl
  have hGt := cdf_lb (1 / 40) t (by norm_num) (by norm_num) (by rw [ht]; positivity)
    (by rw [ht]; norm_num)
  have hT : 3 / 5 ≤ t ^ (1 / 40 : ℝ) := by
    have h5 : ((3 / 5 : ℝ) ^ (40 : ℕ)) ^ (1 / 40 : ℝ) ≤ t ^ (1 / 40 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by rw [ht]; norm_num) (by norm_num)
    have e : ((3 / 5 : ℝ) ^ (40 : ℕ)) ^ (1 / 40 : ℝ) = 3 / 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [e] at h5
    exact h5
  have hT1 : t ^ (1 / 40 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by rw [ht]; positivity) (by rw [ht]; norm_num) (by norm_num)
  rw [Real.rpow_add_one (by rw [ht]; positivity)] at hGt
  rw [Real.one_rpow, Real.one_rpow] at hG1
  have hlow1 : 40 / 41 ≤ (gammaMeasure (1 / 40) 1).real (Iic 1) := by
    refine le_trans ?_ hG1; norm_num
  have hlowt : 3 / 5 * (1 - t) ≤ (gammaMeasure (1 / 40) 1).real (Iic t) := by
    refine le_trans ?_ hGt
    have htp : 0 < t := by rw [ht]; positivity
    have htl : t ≤ 1 := by rw [ht]; norm_num
    set T := t ^ (1 / 40 : ℝ)
    have h7 : 3 / 5 * (1 - t) ≤ T * (1 - t) := mul_le_mul_of_nonneg_right hT (by linarith)
    have h8 : 0 ≤ T * t := mul_nonneg (by linarith) htp.le
    have h9 : 1 / 40 * (T * t) / (1 / 40 + 1) ≤ T * t := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    nlinarith
  have hP := prod_lb (1 / 40) a b 1 t (by norm_num) ha0 hb0
  have hhalf : (1 : ℝ) / 2 ≤ (OMA.S_arxiv_2002_01884.linearGamma (1 / 40) a b).real (Iic (a * 1 + b * t)) := by
    refine le_trans ?_ hP
    have htt : 3 / 5 * (1 - t) ≥ 0 := by rw [ht]; norm_num
    calc (1 : ℝ) / 2 ≤ 40 / 41 * (3 / 5 * (1 - t)) := by rw [ht]; norm_num
      _ ≤ _ := mul_le_mul hlow1 hlowt htt (by positivity)
  have hz : OMA.S_arxiv_2002_01884.mcKayMedian (-19 / 40) 1 c ≤ a * 1 + b * t := by
    unfold OMA.S_arxiv_2002_01884.mcKayMedian OMA.S_arxiv_2002_01884.median
    rw [hα]
    by_cases hbd : BddBelow {x : ℝ | 1 / 2 ≤ (OMA.S_arxiv_2002_01884.linearGamma (1 / 40) a b).real (Iic x)}
    · exact csInf_le hbd hhalf
    · rw [Real.sInf_of_not_bddBelow hbd]
      positivity
  linarith
