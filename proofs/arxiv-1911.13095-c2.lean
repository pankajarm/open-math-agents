import OMAStatements.S_arxiv_1911_13095_c2
import Mathlib

open Real MeasureTheory Set Filter

/-! First conjunct: the merged proof proofs/arxiv-1911.13095.lean (by @pankajarm), copied, with its
final theorem named `parent_main`. Second conjunct (new): `Cd`, by polar coordinates
(`integral_fun_norm_addHaar`), the volume of the Euclidean unit ball and the Gamma integral
`integral_rpow_mul_exp_neg_mul_rpow`. -/

namespace OMA.P1911c2

lemma gconst : Real.sqrt 2 * Real.Gamma ((1 : ℝ) / 2 + 1 / 2) / Real.Gamma ((1 : ℝ) / 2)
    = Real.sqrt (2 / π) := by
  rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.Gamma_one, Real.Gamma_one_half_eq,
    Real.sqrt_div' _ Real.pi_pos.le, mul_one]

lemma gauss : (∫ z : ℝ, |z| * (1 / Real.sqrt (2 * π) * Real.exp (-(1 / 2) * z ^ 2)))
    = Real.sqrt (2 / π) := by
  set c := 1 / Real.sqrt (2 * π) with hc
  have h1 : (fun z : ℝ => |z| * (c * Real.exp (-(1 / 2) * z ^ 2)))
      = fun z => (fun x : ℝ => x * (c * Real.exp (-(1 / 2) * x ^ 2))) |z| := by
    funext z; simp only [sq_abs]
  rw [h1]
  rw [integral_comp_abs (f := fun x : ℝ => x * (c * Real.exp (-(1 / 2) * x ^ 2)))]
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => -c * Real.exp (-(1 / 2) * x ^ 2))
      (x * (c * Real.exp (-(1 / 2) * x ^ 2))) x := by
    intro x _
    have h := (((hasDerivAt_pow 2 x).const_mul (-(1 / 2) : ℝ)).exp).const_mul (-c)
    refine h.congr_deriv ?_
    push_cast; ring
  have hlim : Tendsto (fun x : ℝ => -c * Real.exp (-(1 / 2) * x ^ 2)) atTop (nhds (-c * 0)) := by
    refine Tendsto.const_mul _ ?_
    refine Real.tendsto_exp_atBot.comp ?_
    refine Tendsto.const_mul_atTop_of_neg (by norm_num) ?_
    exact tendsto_pow_atTop (by norm_num)
  have hcont : ContinuousWithinAt (fun x : ℝ => -c * Real.exp (-(1 / 2) * x ^ 2)) (Ici 0) 0 := by
    fun_prop
  have hc0 : 0 ≤ c := by positivity
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hd (fun x hx => by
    have : (0 : ℝ) < x := hx; positivity) hlim]
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.exp_zero, mul_one, zero_sub, neg_neg]
  rw [hc, Real.sqrt_mul (by norm_num), Real.sqrt_div' _ Real.pi_pos.le]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := by positivity
  have hpp : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  linarith

lemma eta_deriv (s : ℝ) : deriv (fun s : ℝ => s * Real.exp (-s)) s = (1 - s) * Real.exp (-s) := by
  have h := (hasDerivAt_id s).mul ((hasDerivAt_neg s).exp)
  have h' : HasDerivAt (fun s : ℝ => s * Real.exp (-s)) ((1 - s) * Real.exp (-s)) s :=
    h.congr_deriv (by simp only [id]; ring)
  exact h'.deriv

lemma eta_int : (∫ s in Ioi (0 : ℝ), |deriv (fun s : ℝ => s * Real.exp (-s)) s|)
    = 2 / Real.exp 1 := by
  simp_rw [eta_deriv]
  have hcont : Continuous (fun s : ℝ => |(1 - s) * Real.exp (-s)|) := by fun_prop
  -- the part on (1, ∞)
  have hd2 : ∀ x ∈ Ici (1 : ℝ), HasDerivAt (fun x => -x * Real.exp (-x))
      ((x - 1) * Real.exp (-x)) x := by
    intro x _
    have h := ((hasDerivAt_id x).neg).mul ((hasDerivAt_neg x).exp)
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, id]; ring
  have hlim : Tendsto (fun x : ℝ => -x * Real.exp (-x)) atTop (nhds (-0)) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg
    refine this.congr (fun x => ?_)
    simp only [pow_one, neg_mul]
  have hnn : ∀ x ∈ Ioi (1 : ℝ), 0 ≤ (x - 1) * Real.exp (-x) := by
    intro x hx; have : (1 : ℝ) < x := hx; have : 0 < x - 1 := by linarith
    positivity
  have hI2 : IntegrableOn (fun x => (x - 1) * Real.exp (-x)) (Ioi 1) :=
    integrableOn_Ioi_deriv_of_nonneg' hd2 hnn hlim
  have hval2 : ∫ x in Ioi (1 : ℝ), (x - 1) * Real.exp (-x) = Real.exp (-1) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd2 hnn hlim]; ring
  have heq2 : EqOn (fun s : ℝ => |(1 - s) * Real.exp (-s)|) (fun x => (x - 1) * Real.exp (-x))
      (Ioi 1) := by
    intro x hx
    have : (1 : ℝ) < x := hx
    simp only
    rw [abs_of_nonpos (by nlinarith [Real.exp_pos (-x)])]; ring
  -- the part on (0, 1]
  have hval1 : ∫ x in Ioc (0 : ℝ) 1, |(1 - x) * Real.exp (-x)| = Real.exp (-1) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have heq : EqOn (fun s : ℝ => |(1 - s) * Real.exp (-s)|) (fun x => (1 - x) * Real.exp (-x))
        (uIcc 0 1) := by
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      simp only
      rw [abs_of_nonneg (mul_nonneg (by linarith [hx.2]) (Real.exp_pos _).le)]
    rw [intervalIntegral.integral_congr heq]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x * Real.exp (-x))]
    · simp
    · intro x _
      have h := (hasDerivAt_id x).mul ((hasDerivAt_neg x).exp)
      refine h.congr_deriv ?_
      simp only [id]; ring
    · exact (by fun_prop : Continuous (fun x : ℝ => (1 - x) * Real.exp (-x))).intervalIntegrable _ _
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hI2.congr_fun heq2.symm measurableSet_Ioi),
    hval1, setIntegral_congr_fun measurableSet_Ioi heq2, hval2, Real.exp_neg]
  ring

theorem parent_main :
    (((∫ z : ℝ, |z| * (1 / Real.sqrt (2 * π) * Real.exp (-(1 / 2) * z ^ 2)))
        = Real.sqrt 2 * Real.Gamma ((1 : ℝ) / 2 + 1 / 2) / Real.Gamma ((1 : ℝ) / 2) ∧
      Real.sqrt 2 * Real.Gamma ((1 : ℝ) / 2 + 1 / 2) / Real.Gamma ((1 : ℝ) / 2)
        = Real.sqrt (2 / π)) ∧
    (∫ s in Set.Ioi (0 : ℝ), |deriv (fun s : ℝ => s * Real.exp (-s)) s|) = 2 / Real.exp 1) :=
  ⟨⟨gauss.trans gconst.symm, gconst⟩, eta_int⟩

theorem Cd (d : ℕ) (hd : 1 ≤ d) :
    (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ * (1 / (2 * π) ^ ((d : ℝ) / 2) * Real.exp (-(1 / 2) * ‖z‖ ^ 2)))
      = Real.sqrt 2 * Real.Gamma ((d : ℝ) / 2 + 1 / 2) / Real.Gamma ((d : ℝ) / 2) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  set c : ℝ := 1 / (2 * π) ^ ((d : ℝ) / 2) with hc
  have h1 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun y : ℝ => y * (c * Real.exp (-(1 / 2) * y ^ 2)))
  rw [h1]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  rw [hfin]
  have hV : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)
      = Real.sqrt π ^ d / Real.Gamma (d / 2 + 1) := by
    rw [measureReal_def, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
  rw [hV]
  have hI : (∫ y in Ioi (0 : ℝ), y ^ (d - 1) • (y * (c * Real.exp (-(1 / 2) * y ^ 2))))
      = c * ((1 / 2 : ℝ) ^ (-((d : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((d : ℝ) + 1) / 2)) := by
    have e : ∀ y ∈ Ioi (0 : ℝ), y ^ (d - 1) • (y * (c * Real.exp (-(1 / 2) * y ^ 2)))
        = c * (y ^ (d : ℝ) * Real.exp (-(1 / 2) * y ^ (2 : ℝ))) := by
      intro y hy
      rw [smul_eq_mul, Real.rpow_natCast, Real.rpow_two]
      have : y ^ d = y ^ (d - 1) * y := by
        rw [← pow_succ]; congr 1; omega
      rw [this]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by have : (0:ℝ) ≤ d := d.cast_nonneg; linarith) (by norm_num)]
  rw [hI]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hG : Real.Gamma ((d : ℝ) / 2 + 1) = (d / 2) * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  have hGp : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpi : Real.sqrt π ^ d = π ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  have h2pi : (2 * π) ^ ((d : ℝ) / 2) = 2 ^ ((d : ℝ) / 2) * π ^ ((d : ℝ) / 2) :=
    Real.mul_rpow (by norm_num) Real.pi_pos.le
  have hhalf : (1 / 2 : ℝ) ^ (-((d : ℝ) + 1) / 2) = 2 ^ ((d : ℝ) / 2) * Real.sqrt 2 := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow,
      ← Real.rpow_add (by norm_num)]
    congr 1; ring
  have harg : ((d : ℝ) + 1) / 2 = (d : ℝ) / 2 + 1 / 2 := by ring
  rw [hc, hpi, hG, h2pi, hhalf, harg, nsmul_eq_mul, smul_eq_mul]
  have hp1 : 0 < (2 : ℝ) ^ ((d : ℝ) / 2) := by positivity
  have hp2 : 0 < π ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  field_simp

theorem Cd_pos (d : ℕ) (hd : 1 ≤ d) :
    0 < Real.sqrt 2 * Real.Gamma ((d : ℝ) / 2 + 1 / 2) / Real.Gamma ((d : ℝ) / 2) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : 0 < Real.Gamma ((d : ℝ) / 2 + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

end OMA.P1911c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_13095_c2.main :=
  ⟨OMA.P1911c2.parent_main, fun d hd => ⟨OMA.P1911c2.Cd d hd, OMA.P1911c2.Cd_pos d hd⟩⟩
