import OMAStatements.S_mo_361148
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_361148
open scoped ENNReal NNReal

namespace OMA_H_S

theorem cheb_le (k : ℕ) (t : ℝ) (ht : 1 ≤ t) : cheb k t ≤ (2*t)^k := by
  have h0 : 0 ≤ t^2 - 1 := by nlinarith
  have h1 : Real.sqrt (t^2-1) ≤ t := by
    rw [Real.sqrt_le_left (by linarith)]; linarith
  have h2 := Real.sqrt_nonneg (t^2-1)
  have a : (t + Real.sqrt (t^2 - 1))^k ≤ (2*t)^k :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have b : (t - Real.sqrt (t^2 - 1))^k ≤ (2*t)^k :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  unfold cheb; linarith

theorem fact_le (k : ℕ) (hk : 0 < k) : (2*k).factorial + 1 ≤ (2*k)^(2*k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  have e : 2*(j+1) = (2*j+1)+1 := by ring
  rw [e, Nat.factorial_succ, pow_succ']
  have h := Nat.factorial_le_pow (2*j+1)
  have h2 : (2*j+1)^(2*j+1) < (2*j+1+1)^(2*j+1) := Nat.pow_lt_pow_left (by omega) (by omega)
  have h3 : (2*j+1).factorial + 1 ≤ (2*j+1+1)^(2*j+1) := by omega
  calc (2*j+1+1) * (2*j+1).factorial + 1 ≤ (2*j+1+1) * ((2*j+1).factorial + 1) := by
        rw [mul_add]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ h3

theorem moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → ℝ) (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (k : ℕ) (hk : 0 < k) (q : ℝ) (hq : 0 < q)
    (tail : ∀ w : ℝ, 2 < w → μ.real {x | w ≤ W x} ≤ Real.exp (-(q/4 * w))) :
    ∫⁻ x, ENNReal.ofReal (W x ^ ((2*k : ℕ) : ℝ)) ∂μ ≤
      ENNReal.ofReal (4^k + (4/q)^(2*k) * (2*k).factorial) := by
  have hp : (0:ℝ) < ((2*k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2*k)
  rw [lintegral_rpow_eq_lintegral_meas_le_mul μ (Eventually.of_forall hW0) hW.aemeasurable hp]
  set m : ℕ := 2*k - 1 with hm
  have hpm : ((2*k : ℕ) : ℝ) - 1 = (m:ℝ) := by
    rw [hm, Nat.cast_sub (by omega)]; simp
  simp only [hpm, Real.rpow_natCast]
  have hb : ∀ t ∈ Ioi (0:ℝ), μ {a | t ≤ W a} * ENNReal.ofReal (t^m) ≤
      (Ioc (0:ℝ) 2).indicator (fun t => ENNReal.ofReal (t^m)) t +
      ENNReal.ofReal (t^m * Real.exp (-(q/4 * t))) := by
    intro t ht
    have ht' : 0 < t := ht
    by_cases h : t ≤ 2
    · rw [indicator_of_mem (show t ∈ Ioc (0:ℝ) 2 from ⟨ht', h⟩)]
      refine le_trans ?_ le_self_add
      exact mul_le_of_le_one_left zero_le prob_le_one
    · have h2 : 2 < t := not_le.1 h
      refine le_trans ?_ le_add_self
      rw [mul_comm (t^m), ENNReal.ofReal_mul (Real.exp_nonneg _)]
      refine mul_le_mul_left ?_ _
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (tail t h2)
  have hm1 : Measurable (fun t : ℝ => ENNReal.ofReal (t^m)) := by fun_prop
  have I1 : ∫⁻ t in Ioi (0:ℝ), (Ioc (0:ℝ) 2).indicator (fun t => ENNReal.ofReal (t^m)) t
      = ENNReal.ofReal (2^(2*k) / ((2*k : ℕ):ℝ)) := by
    rw [setLIntegral_indicator measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2), integral_pow]
      have e : m + 1 = 2*k := by omega
      have e' : (m:ℝ) + 1 = ((2*k : ℕ):ℝ) := by exact_mod_cast e
      rw [e, e', zero_pow (by omega), sub_zero]
    · exact (continuous_pow m).integrableOn_Ioc
    · exact (ae_restrict_iff' measurableSet_Ioc).2
        (Eventually.of_forall fun t ht => pow_nonneg ht.1.le _)
  have I2 : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^m * Real.exp (-(q/4 * t)))
      = ENNReal.ofReal ((4/q)^(2*k) * m.factorial) := by
    have G := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((2*k : ℕ):ℝ)) (r := q/4) hp (by positivity)
    simp only [hpm, Real.rpow_natCast] at G
    have e' : ((2*k : ℕ):ℝ) = (m:ℝ) + 1 := by linarith
    have G2 : Real.Gamma ((2*k : ℕ):ℝ) = m.factorial := by
      rw [e', Real.Gamma_nat_eq_factorial]
    rw [G2, one_div_div] at G
    rw [← ofReal_integral_eq_lintegral_ofReal, G]
    · by_contra h
      rw [integral_undef h] at G
      have : (0:ℝ) < (4/q)^(2*k) * m.factorial := by
        have := Nat.factorial_pos m
        positivity
      linarith
    · exact (ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun t (ht : 0 < t) => mul_nonneg (pow_nonneg ht.le _) (Real.exp_nonneg _))
  have hI : ∫⁻ t in Ioi (0:ℝ), μ {a | t ≤ W a} * ENNReal.ofReal (t^m) ≤
      ENNReal.ofReal (2^(2*k) / ((2*k : ℕ):ℝ)) + ENNReal.ofReal ((4/q)^(2*k) * m.factorial) := by
    rw [← I1, ← I2, ← lintegral_add_left (hm1.indicator measurableSet_Ioc)]
    exact setLIntegral_mono' measurableSet_Ioi hb
  refine le_trans (mul_le_mul_right hI _) ?_
  have hf : (((2*k).factorial : ℕ):ℝ) = ((2*k : ℕ):ℝ) * m.factorial := by
    have e : 2*k = m+1 := by omega
    rw [e, Nat.factorial_succ]; push_cast; ring
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hp.le]
  apply ENNReal.ofReal_le_ofReal
  rw [hf, mul_add, mul_div_cancel₀ _ hp.ne', pow_mul]
  norm_num
  apply le_of_eq; ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_361148.main := by
  intro F n hn m v hv P hP d hd hPd f σ ε hε
  set μ := gaussian n m v with hμ
  have : IsProbabilityMeasure μ := by rw [hμ]; unfold gaussian; infer_instance
  have hf : Continuous f := MvPolynomial.continuous_eval P
  set k := P.totalDegree with hk
  rcases Nat.eq_zero_or_pos k with h0 | hk0
  · have hC := (MvPolynomial.totalDegree_eq_zero_iff_eq_C).1 h0
    set b := P.coeff 0
    have hb : b ≠ 0 := by
      intro h; apply hP; rw [hC, h, map_zero]
    have hfb : f = fun _ => b := by
      funext x
      show MvPolynomial.eval x P = b
      rw [hC, MvPolynomial.eval_C]
    have hσ : σ = 0 := by
      show Real.sqrt (variance f μ) = 0
      rw [hfb, variance_eq_integral aemeasurable_const]
      simp
    have he : {x | |f x| ≤ ε * σ} = ∅ := by
      rw [hσ, mul_zero, hfb]
      ext x; simp [hb]
    rw [he, measureReal_empty]
    positivity
  have hpos : μ.IsOpenPosMeasure := by
    have : (gaussianReal m v).IsOpenPosMeasure :=
      (gaussianReal_absolutelyContinuous' m hv).isOpenPosMeasure
    rw [hμ]; unfold gaussian; infer_instance
  set p := μ.real {x | |f x| ≤ ε * σ} with hpdef
  have hp1 : p ≤ 1 := measureReal_le_one
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  rcases lt_or_ge 1 ε with h1 | h1
  · have : (1:ℝ) ≤ ε ^ ((d:ℝ)⁻¹) := Real.one_le_rpow h1.le (by positivity)
    nlinarith
  rcases (show 0 ≤ p from measureReal_nonneg).eq_or_lt with hp0 | hp0
  · rw [← hp0]; positivity
  have key : ∀ c : ℝ, ε * σ < c → 0 < c →
      MemLp f 2 μ ∧ ∫ x, (f x)^2 ∂μ ≤ c^2 * (8*k/p)^(2*k) := by
    intro c hc hc0
    set q := μ.real {x | |f x| < c} with hq
    have hpq : p ≤ q := measureReal_mono (fun x (hx : |f x| ≤ ε * σ) => lt_of_le_of_lt hx hc)
    have hq0 : 0 < q := lt_of_lt_of_le hp0 hpq
    have hr : μ.real {x | c ≤ |f x|} = 1 - q := by
      have hm : MeasurableSet {x | |f x| < c} := (isOpen_lt hf.abs continuous_const).measurableSet
      have e : {x | c ≤ |f x|} = {x | |f x| < c}ᶜ := by
        ext x; simp
      rw [e, probReal_compl_eq_one_sub hm]
    set W : (Fin n → ℝ) → ℝ := fun x => (|f x| / c) ^ ((k:ℝ)⁻¹) with hW
    have hW0 : ∀ x, 0 ≤ W x := fun x => by positivity
    have hWm : Measurable W := by
      have := hf.measurable
      fun_prop
    have hWk : ∀ x, W x ^ k = |f x| / c := fun x =>
      Real.rpow_inv_natCast_pow (by positivity) hk0.ne'
    have tail : ∀ w : ℝ, 2 < w → μ.real {x | w ≤ W x} ≤ Real.exp (-(q/4 * w)) := by
      intro w hw
      have hD := F n hn m v hv P hk0 c (w/2) hc0 (by linarith)
      have sub : {x | w ≤ W x} ⊆ {x | c * cheb k (w/2) ≤ |f x|} := by
        intro x (hx : w ≤ W x)
        have h2 : w^k ≤ |f x| / c := by
          rw [← hWk]; exact pow_le_pow_left₀ (by linarith) hx _
        have h3 := OMA_H_S.cheb_le k (w/2) (by linarith)
        have e : 2 * (w/2) = w := by ring
        rw [e] at h3
        have h4 := (le_div_iff₀ hc0).1 h2
        show c * cheb k (w/2) ≤ |f x|
        nlinarith [mul_le_mul_of_nonneg_left h3 hc0.le]
      refine le_trans (measureReal_mono sub) (le_trans hD ?_)
      change μ.real {x | c ≤ |f x|} ^ ((w/2+1)/2 : ℝ) ≤ _
      rw [hr]
      have hq1 : q ≤ 1 := measureReal_le_one
      have e1 : 1 - q ≤ Real.exp (-q) := by
        have := Real.add_one_le_exp (-q); linarith
      refine le_trans (Real.rpow_le_rpow (by linarith) e1 (by linarith)) ?_
      rw [← Real.exp_mul]
      apply Real.exp_le_exp.2
      nlinarith
    have mom := OMA_H_S.moment μ W hWm hW0 k hk0 q hq0 tail
    have e2 : ∀ x, W x ^ ((2*k : ℕ):ℝ) = (f x)^2 / c^2 := by
      intro x
      rw [Real.rpow_natCast, mul_comm, pow_mul, hWk, div_pow, sq_abs]
    simp only [e2] at mom
    have hnn : ∀ x, 0 ≤ (f x)^2 / c^2 := fun x => by positivity
    have hcont : Continuous (fun x => (f x)^2 / c^2) := (hf.pow 2).div_const _
    have hint : Integrable (fun x => (f x)^2 / c^2) μ := by
      refine ⟨hcont.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
      exact lt_of_le_of_lt mom ENNReal.ofReal_lt_top
    have hint2 : Integrable (fun x => (f x)^2) μ := by
      refine (hint.mul_const (c^2)).congr (Eventually.of_forall fun x => ?_)
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hc0.ne')
    refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hint2, ?_⟩
    have hI : ∫ x, (f x)^2 / c^2 ∂μ ≤ 4^k + (4/q)^(2*k) * (2*k).factorial := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hcont.aestronglyMeasurable]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) mom
    rw [integral_div, div_le_iff₀ (by positivity), mul_comm] at hI
    refine le_trans hI (mul_le_mul_of_nonneg_left ?_ (sq_nonneg c))
    have a1 : (4/q)^(2*k) ≤ (4/p)^(2*k) := by
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div_of_nonneg_left (by norm_num) hp0 hpq
    have a2 : (4:ℝ)^k ≤ (4/p)^(2*k) := by
      have : (4:ℝ) ≤ 4/p := by
        rw [le_div_iff₀ hp0]; linarith
      calc (4:ℝ)^k ≤ 4^(2*k) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) this _
    have a3 : (((2*k).factorial : ℕ) : ℝ) + 1 ≤ (2*(k:ℝ))^(2*k) := by
      exact_mod_cast OMA_H_S.fact_le k hk0
    have e3 : (8*(k:ℝ)/p)^(2*k) = (4/p)^(2*k) * (2*(k:ℝ))^(2*k) := by
      rw [← mul_pow]; congr 1; ring
    rw [e3]
    have a4 : (4/q)^(2*k) * ((2*k).factorial : ℝ) ≤ (4/p)^(2*k) * ((2*k).factorial : ℝ) :=
      mul_le_mul_of_nonneg_right a1 (Nat.cast_nonneg _)
    have a5 := mul_le_mul_of_nonneg_left a3 (show (0:ℝ) ≤ (4/p)^(2*k) by positivity)
    rw [mul_add, mul_one] at a5
    linarith
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hmem := (key (ε*σ+1) (by linarith) (by positivity)).1
  have hvar0 : variance f μ ≠ 0 := by
    intro h
    rw [variance_eq_integral hf.aemeasurable] at h
    have hi : Integrable (fun x => (f x - ∫ y, f y ∂μ)^2) μ :=
      (hmem.sub (memLp_const _)).integrable_sq
    have h2 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi).1 h
    have h3 : f =ᵐ[μ] fun _ => ∫ y, f y ∂μ := by
      filter_upwards [h2] with x hx
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)
    have h4 := (Continuous.ae_eq_iff_eq μ hf continuous_const).1 h3
    have h5 : P = MvPolynomial.C (∫ y, f y ∂μ) := by
      apply MvPolynomial.funext
      intro x
      rw [MvPolynomial.eval_C]
      exact congrFun h4 x
    have : k = 0 := by rw [hk, h5, MvPolynomial.totalDegree_C]
    omega
  have hvpos : 0 < variance f μ := lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hvar0)
  have hσpos : 0 < σ := Real.sqrt_pos.2 hvpos
  have hσ2 : σ^2 = variance f μ := Real.sq_sqrt hvpos.le
  set M := (8*(k:ℝ)/p)^(2*k) with hM
  have lim : σ^2 ≤ (ε*σ)^2 * M := by
    have ht : Tendsto (fun c : ℝ => c^2 * M) (nhdsWithin (ε*σ) (Ioi (ε*σ))) (nhds ((ε*σ)^2 * M)) :=
      (((continuous_pow 2).mul continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with c (hc : ε*σ < c)
    have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hc
    rw [hσ2]
    exact le_trans (variance_le_expectation_sq hf.aestronglyMeasurable) (key c hc hc0).2
  have h6 : 1 ≤ (ε * (8*(k:ℝ)/p)^k)^2 := by
    have e : (ε*σ)^2 * M = σ^2 * (ε * (8*(k:ℝ)/p)^k)^2 := by
      rw [hM, mul_comm 2 k, pow_mul]; ring
    rw [e] at lim
    exact le_of_mul_le_mul_left (by rwa [mul_one]) (pow_pos hσpos 2)
  have h7 : 1 ≤ ε * (8*(k:ℝ)/p)^k := by
    have : (0:ℝ) ≤ ε * (8*(k:ℝ)/p)^k := by positivity
    nlinarith
  have h8 : p^k ≤ ε * (8*(k:ℝ))^k := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hp0 _), one_mul] at h7
    exact h7
  have h9 : p ≤ ε^((k:ℝ)⁻¹) * (8*k) := by
    have := Real.rpow_le_rpow (by positivity) h8 (show (0:ℝ) ≤ (k:ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast hp0.le hk0.ne', Real.mul_rpow hε (by positivity),
      Real.pow_rpow_inv_natCast (by positivity) hk0.ne'] at this
  have hε0 : 0 < ε := by
    rcases hε.eq_or_lt with h | h
    · rw [← h, zero_mul] at h7; linarith
    · exact h
  have hkd : (k:ℝ) ≤ d := by exact_mod_cast hPd
  have h10 : ε^((k:ℝ)⁻¹) ≤ ε^((d:ℝ)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 h1 (inv_anti₀ (by exact_mod_cast hk0) hkd)
  have h11 : (0:ℝ) ≤ ε^((d:ℝ)⁻¹) := by positivity
  calc p ≤ ε^((k:ℝ)⁻¹) * (8*k) := h9
    _ ≤ ε^((d:ℝ)⁻¹) * (16*d) := mul_le_mul h10 (by linarith) (by positivity) h11
    _ = 16 * d * ε ^ ((d : ℝ)⁻¹) := by ring
