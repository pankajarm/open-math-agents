import OMAStatements.S_mo_501362_c2
import Mathlib

namespace mo_501362_c2_proof

open MeasureTheory Real
open OMA.S_mo_501362_c2

/-- the trigonometric polynomial (2 - 2 cos n y)/(2 - 2 cos y) -/
noncomputable def P : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => fun _ => 1
  | (n + 2) => fun y => 2 * P (n + 1) y - P n y + 2 * cos ((n + 1) * y)

theorem P_eq : ∀ (n : ℕ) (y : ℝ), P n y * (2 - 2 * cos y) = 2 - 2 * cos (n * y)
  | 0, y => by simp [P]
  | 1, y => by simp [P]
  | (n + 2), y => by
    have h1 := P_eq (n + 1) y
    have h2 := P_eq n y
    have e1 : cos (((n + 2 : ℕ) : ℝ) * y) = cos ((n + 1) * y) * cos y - sin ((n + 1) * y) * sin y := by
      rw [← cos_add]; congr 1; push_cast; ring
    have e2 : cos ((n : ℝ) * y) = cos ((n + 1) * y) * cos y + sin ((n + 1) * y) * sin y := by
      rw [← cos_sub]; congr 1; ring
    push_cast at h1 
    rw [e1]; rw [e2] at h2
    simp only [P]
    linear_combination 2 * h1 - h2

theorem P_cont : ∀ n : ℕ, Continuous (P n)
  | 0 => continuous_const
  | 1 => continuous_const
  | (n + 2) => by
    have h1 := P_cont (n + 1)
    have h2 := P_cont n
    simp only [P]
    fun_prop

theorem int_cos (n : ℕ) : ∫ y in (-π)..π, cos (((n : ℝ) + 1) * y) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun y => cos y) (by positivity), integral_cos]
  have : sin (((n : ℝ) + 1) * π) = 0 := by exact_mod_cast sin_nat_mul_pi (n + 1)
  simp [this]

theorem P_int : ∀ n : ℕ, ∫ y in (-π)..π, P n y = 2 * π * n
  | 0 => by simp [P]
  | 1 => by simp [P]; ring
  | (n + 2) => by
    have h1 := P_int (n + 1)
    have h2 := P_int n
    have i1 : IntervalIntegrable (P (n + 1)) volume (-π) π := (P_cont _).intervalIntegrable _ _
    have i2 : IntervalIntegrable (P n) volume (-π) π := (P_cont _).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun y => 2 * cos (((n : ℝ) + 1) * y)) volume (-π) π :=
      (by fun_prop : Continuous fun y => 2 * cos (((n : ℝ) + 1) * y)).intervalIntegrable _ _
    simp only [P]
    rw [intervalIntegral.integral_add ((i1.const_mul 2).sub i2) i3,
      intervalIntegral.integral_sub (i1.const_mul 2) i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, int_cos, h1, h2]
    push_cast; ring

theorem cos_lt {y : ℝ} (h1 : -π ≤ y) (h2 : y ≤ π) (h0 : y ≠ 0) : 0 < 2 - 2 * cos y := by
  have : cos y < 1 := by
    refine lt_of_le_of_ne (cos_le_one y) fun h => h0 ?_
    exact (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).mp h
  linarith

theorem bd {y : ℝ} (h1 : -π ≤ y) (h2 : y ≤ π) (h0 : y ≠ 0) (n : ℕ) :
    0 ≤ P n y - (2 - 2 * cos (n * y)) / y ^ 2 ∧ P n y - (2 - 2 * cos (n * y)) / y ^ 2 ≤ 1 := by
  have hc := cos_lt h1 h2 h0
  have hP : P n y = (2 - 2 * cos (n * y)) / (2 - 2 * cos y) := by
    rw [eq_div_iff hc.ne', P_eq]
  have hN : 0 ≤ 2 - 2 * cos (n * y) := by linarith [cos_le_one (n * y)]
  have hN' : 2 - 2 * cos (n * y) ≤ 4 := by linarith [neg_one_le_cos (n * y)]
  have hy2 : 0 < y ^ 2 := by positivity
  have hle : 2 - 2 * cos y ≤ y ^ 2 := by linarith [one_sub_sq_div_two_le_cos (x := y)]
  -- y² ≤ (2 - 2 cos y)(1 + y²/4)
  have key : y ^ 2 ≤ (2 - 2 * cos y) * (1 + y ^ 2 / 4) := by
    have hh : 2 - 2 * cos y = 4 * sin (y / 2) ^ 2 := by
      have := cos_sq' (y / 2)
      have h3 := cos_two_mul (y / 2)
      rw [show 2 * (y / 2) = y by ring] at h3
      rw [h3, this]; ring
    have hs : (y / 2) ^ 2 * cos (y / 2) ^ 2 ≤ sin (y / 2) ^ 2 := by
      have aux : ∀ z : ℝ, 0 ≤ z → z ≤ π / 2 → z ^ 2 * cos z ^ 2 ≤ sin z ^ 2 := by
        intro z hz hz'
        rcases hz'.lt_or_eq with h | h
        · have hcz : 0 < cos z := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h⟩
          have := le_tan hz h
          rw [tan_eq_sin_div_cos, le_div_iff₀ hcz] at this
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) this 2
        · rw [h]; simp
      rcases le_total 0 y with h | h
      · exact aux _ (by linarith) (by linarith)
      · have := aux (-(y / 2)) (by linarith) (by linarith)
        simpa using this
    rw [cos_sq'] at hs
    rw [hh]
    nlinarith
  have e : P n y - (2 - 2 * cos (n * y)) / y ^ 2 =
      (2 - 2 * cos (n * y)) * ((y ^ 2 - (2 - 2 * cos y)) / ((2 - 2 * cos y) * y ^ 2)) := by
    rw [hP]
    have hc' := hc.ne'
    have hy' := hy2.ne'
    generalize 2 - 2 * cos y = D at *
    field_simp
  have k1 : 0 ≤ (y ^ 2 - (2 - 2 * cos y)) / ((2 - 2 * cos y) * y ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  have k2 : (y ^ 2 - (2 - 2 * cos y)) / ((2 - 2 * cos y) * y ^ 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [e]
  exact ⟨mul_nonneg hN k1, by nlinarith⟩

theorem g_int : Integrable (fun y : ℝ => (2 - 2 * cos y) / y ^ 2) := by
  have hm : Measurable (fun y : ℝ => (2 - 2 * cos y) / y ^ 2) :=
    (by fun_prop : Measurable fun y : ℝ => 2 - 2 * cos y).div (by fun_prop)
  refine (integrable_inv_one_add_sq.const_mul 5).mono' hm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have hN : 0 ≤ 2 - 2 * cos y := by linarith [cos_le_one y]
  rw [norm_of_nonneg (by positivity)]
  rcases eq_or_ne y 0 with rfl | h0
  · simp
  have hy2 : 0 < y ^ 2 := by positivity
  rw [← div_eq_mul_inv, div_le_div_iff₀ hy2 (by positivity)]
  have hle : 2 - 2 * cos y ≤ y ^ 2 := by linarith [one_sub_sq_div_two_le_cos (x := y)]
  nlinarith [neg_one_le_cos y, mul_nonneg hy2.le hN]

theorem g_val : ∫ y : ℝ, (2 - 2 * cos y) / y ^ 2 = 2 * π := by
  have hlim := intervalIntegral_tendsto_integral g_int
    (a := fun n : ℕ => -(((n : ℝ) + 1) * π)) (b := fun n : ℕ => ((n : ℝ) + 1) * π)
    (l := Filter.atTop)
    (Filter.tendsto_neg_atTop_atBot.comp
      ((Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const pi_pos))
    ((Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const pi_pos)
  refine tendsto_nhds_unique hlim ?_
  rw [tendsto_iff_dist_tendsto_zero]
  have hz : Filter.Tendsto (fun n : ℕ => (2 * π) * (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * π)
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hz
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hsub : ∫ y in (-(((n : ℝ) + 1) * π))..(((n : ℝ) + 1) * π), (2 - 2 * cos y) / y ^ 2 =
      (1 / ((n : ℝ) + 1)) * ∫ y in (-π)..π, (2 - 2 * cos (((n + 1 : ℕ) : ℝ) * y)) / y ^ 2 := by
    have := intervalIntegral.integral_comp_mul_left (a := -π) (b := π)
      (fun y => (2 - 2 * cos y) / y ^ 2) hn
    rw [smul_eq_mul, mul_neg, eq_inv_mul_iff_mul_eq₀ hn] at this
    rw [← this, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    push_cast
    rcases eq_or_ne y 0 with rfl | h0
    · simp
    · field_simp
  have hi : IntervalIntegrable (fun y => (2 - 2 * cos (((n + 1 : ℕ) : ℝ) * y)) / y ^ 2) volume (-π) π := by
    have := (g_int.comp_mul_left' (R := ((n + 1 : ℕ) : ℝ)) (by positivity)).const_mul (((n + 1 : ℕ) : ℝ) ^ 2)
    refine (this.congr (ae_of_all _ fun y => ?_)).intervalIntegrable
    have : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    rcases eq_or_ne y 0 with rfl | h0
    · simp
    · field_simp
  have hd : ‖∫ y in (-π)..π, (P (n + 1) y - (2 - 2 * cos (((n + 1 : ℕ) : ℝ) * y)) / y ^ 2)‖ ≤ 1 * |π - -π| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    filter_upwards [(measure_singleton (0:ℝ) : volume {(0:ℝ)} = 0) |> compl_mem_ae_iff.mpr] with y hy hm
    rw [Set.uIoc_of_le (by linarith [pi_pos])] at hm
    have := bd hm.1.le hm.2 hy (n + 1)
    rw [norm_of_nonneg this.1]; exact this.2
  rw [intervalIntegral.integral_sub ((P_cont _).intervalIntegrable _ _) hi, P_int] at hd
  rw [hsub, Real.dist_eq]
  set J := ∫ y in (-π)..π, (2 - 2 * cos (((n + 1 : ℕ) : ℝ) * y)) / y ^ 2
  have e : 1 / ((n : ℝ) + 1) * J - 2 * π = -((1 / ((n : ℝ) + 1)) * (2 * π * ((n + 1 : ℕ) : ℝ) - J)) := by
    push_cast; field_simp; ring
  rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / ((n : ℝ) + 1)), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [Real.norm_eq_abs] at hd
  refine hd.trans ?_
  rw [sub_neg_eq_add, abs_of_pos (by positivity)]; linarith

theorem scaled (k : ℤ) : Integrable (fun y : ℝ => (2 - 2 * cos (k * y)) / y ^ 2) ∧
    ∫ y : ℝ, (2 - 2 * cos (k * y)) / y ^ 2 = 2 * π * |(k : ℝ)| := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have e : (fun y : ℝ => (2 - 2 * cos (k * y)) / y ^ 2) =
      fun y => (k : ℝ) ^ 2 * ((2 - 2 * cos (k * y)) / (k * y) ^ 2) := by
    funext y
    rcases eq_or_ne y 0 with rfl | h0
    · simp
    · field_simp
  rw [e]
  refine ⟨(g_int.comp_mul_left' hk').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun y => (2 - 2 * cos y) / y ^ 2), g_val,
    smul_eq_mul, abs_inv, ← sq_abs (k : ℝ)]
  have : |(k : ℝ)| ≠ 0 := abs_ne_zero.mpr hk'
  field_simp

theorem circ (k : ℤ) :
    Integrable (fun y : ℝ => (2 - 2 * cos (k * y)) / ‖1 - Complex.exp (y * Complex.I)‖ ^ 2)
      (volume.restrict (Set.Ioc (-π) π)) ∧
    ∫ y in Set.Ioc (-π) π, (2 - 2 * cos (k * y)) / ‖1 - Complex.exp (y * Complex.I)‖ ^ 2 =
      2 * π * |(k : ℝ)| := by
  have hk : ∀ y : ℝ, cos (k * y) = cos ((k.natAbs : ℝ) * y) := by
    intro y
    rcases Int.natAbs_eq k with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  have hnorm : ∀ y : ℝ, ‖1 - Complex.exp (y * Complex.I)‖ ^ 2 = 2 - 2 * cos y := by
    intro y
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    nlinarith [sin_sq_add_cos_sq y]
  have hae : (fun y : ℝ => (2 - 2 * cos (k * y)) / ‖1 - Complex.exp (y * Complex.I)‖ ^ 2)
      =ᵐ[volume.restrict (Set.Ioc (-π) π)] P k.natAbs := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(measure_singleton (0:ℝ) : volume {(0:ℝ)} = 0) |> compl_mem_ae_iff.mpr] with y hy hm
    rw [hnorm, hk, ← P_eq, mul_div_cancel_right₀]
    exact (cos_lt hm.1.le hm.2 hy).ne'
  refine ⟨(((P_cont _).integrableOn_Ioc)).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le (by linarith [pi_pos]), P_int]
  congr 1
  simp [Nat.cast_natAbs]

noncomputable def e (k : ℤ) (x : ℝ) : ℂ := Complex.exp (((k * x : ℝ) : ℂ) * Complex.I)

theorem e_norm (k x) : ‖e k x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem sm_e {c : ℤ → ℂ} (h : Summable fun k => ‖c k‖) (x : ℝ) : Summable fun k => c k * e k x :=
  Summable.of_norm (by simpa [e_norm] using h)

theorem second {c : ℤ → ℂ} (h : Summable fun k => ‖c k‖) (x y : ℝ) :
    2 * fs c x - fs c (x + y) - fs c (x - y) =
      ∑' k : ℤ, c k * e k x * ((2 - 2 * cos (k * y) : ℝ) : ℂ) := by
  have h1 := sm_e h
  change 2 * (∑' k, c k * e k x) - (∑' k, c k * e k (x + y)) - (∑' k, c k * e k (x - y)) = _
  rw [← tsum_mul_left, ← ((h1 x).mul_left 2).tsum_sub (h1 _),
    ← (((h1 x).mul_left 2).sub (h1 _)).tsum_sub (h1 _)]
  refine tsum_congr fun k => ?_
  have a1 : e k (x + y) = e k x * Complex.exp (((k * y : ℝ) : ℂ) * Complex.I) := by
    rw [e, e, ← Complex.exp_add]; congr 1; push_cast; ring
  have a2 : e k (x - y) = e k x * Complex.exp (-((k * y : ℝ) : ℂ) * Complex.I) := by
    rw [e, e, ← Complex.exp_add]; congr 1; push_cast; ring
  have a3 := Complex.two_cos (((k * y : ℝ) : ℂ))
  rw [a1, a2, Complex.ofReal_sub, Complex.ofReal_mul 2, Complex.ofReal_cos, Complex.ofReal_ofNat, a3]
  ring

theorem der {c : ℤ → ℂ} (h0 : Summable fun k => ‖c k‖) (h1 : Summable fun k : ℤ => |(k : ℝ)| * ‖c k‖)
    (x : ℝ) : HasDerivAt (fs c) (fs (fun k => (k : ℂ) * Complex.I * c k) x) x := by
  have hg : ∀ (k : ℤ) (y : ℝ), HasDerivAt (fun y => c k * e k y) ((k : ℂ) * Complex.I * c k * e k y) y := by
    intro k y
    have h : HasDerivAt (fun y : ℝ => (((k : ℝ) * y : ℝ) : ℂ) * Complex.I) ((k : ℂ) * Complex.I) y := by
      have := (((hasDerivAt_id y).const_mul (k : ℝ)).ofReal_comp).mul_const Complex.I
      simpa using this
    have h2 := h.cexp.const_mul (c k)
    refine h2.congr_deriv ?_
    change c k * (e k y * _) = _
    ring
  have hb : ∀ (k : ℤ) (y : ℝ), ‖(k : ℂ) * Complex.I * c k * e k y‖ ≤ |(k : ℝ)| * ‖c k‖ := by
    intro k y; simp [e_norm]
  exact hasDerivAt_tsum h1 hg hb (sm_e h0 0) x

theorem ker {c : ℤ → ℂ} (h0 : Summable fun k => ‖c k‖) (h1 : Summable fun k : ℤ => |(k : ℝ)| * ‖c k‖)
    (μ : Measure ℝ) (w : ℝ → ℝ) (hwm : Measurable w) (hw : ∀ y, 0 ≤ w y)
    (hi : ∀ k : ℤ, Integrable (fun y : ℝ => (2 - 2 * cos (k * y)) / w y) μ)
    (hv : ∀ k : ℤ, ∫ y, (2 - 2 * cos (k * y)) / w y ∂μ = 2 * π * |(k : ℝ)|) (x : ℝ) :
    Integrable (fun y => (2 * fs c x - fs c (x + y) - fs c (x - y)) / (w y : ℂ)) μ ∧
    fs (half c) x = (1 / (2 * π) : ℝ) * ∫ y, (2 * fs c x - fs c (x + y) - fs c (x - y)) / (w y : ℂ) ∂μ := by
  let F : ℤ → ℝ → ℂ := fun k y => c k * e k x * (((2 - 2 * cos (k * y)) / w y : ℝ) : ℂ)
  have hF : ∀ k, Integrable (F k) μ := fun k => (hi k).ofReal.const_mul _
  have hn : ∀ k, ∫ y, ‖F k y‖ ∂μ = 2 * π * (|(k : ℝ)| * ‖c k‖) := by
    intro k
    have : ∀ y, ‖F k y‖ = ‖c k‖ * ((2 - 2 * cos (k * y)) / w y) := by
      intro y
      have hN : 0 ≤ 2 - 2 * cos (k * y) := by linarith [cos_le_one (k * y)]
      simp only [F, norm_mul, e_norm, mul_one, Complex.norm_real]
      rw [norm_of_nonneg (div_nonneg hN (hw y))]
    simp only [this]
    rw [integral_const_mul, hv]; ring
  have hs : Summable fun k => ∫ y, ‖F k y‖ ∂μ := by simp only [hn]; exact h1.mul_left _
  have hfun : (fun y => (2 * fs c x - fs c (x + y) - fs c (x - y)) / (w y : ℂ)) = fun y => ∑' k, F k y := by
    funext y
    rw [second h0, ← tsum_div_const]
    refine tsum_congr fun k => ?_
    simp only [F]; push_cast; ring
  rw [hfun]
  have hcont : Continuous (fs c) := continuous_iff_continuousAt.mpr fun x => (der h0 h1 x).continuousAt
  have hmeas : Measurable fun y => (2 * fs c x - fs c (x + y) - fs c (x - y)) / (w y : ℂ) :=
    (by fun_prop : Continuous fun y => 2 * fs c x - fs c (x + y) - fs c (x - y)).measurable.div
      (Complex.measurable_ofReal.comp hwm)
  rw [hfun] at hmeas
  refine ⟨⟨hmeas.aestronglyMeasurable, ?_⟩, ?_⟩
  · have hle : ∀ y, ‖∑' k, F k y‖ₑ ≤ ∑' k, ‖F k y‖ₑ := fun y => enorm_tsum_le_tsum_enorm
    refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_tsum fun k => (hF k).aestronglyMeasurable.enorm]
    simp only [← ofReal_integral_norm_eq_lintegral_enorm (hF _)]
    exact hs.tsum_ofReal_lt_top
  rw [← integral_tsum_of_summable_integral_norm hF hs, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  simp only [F]
  rw [integral_const_mul]
  have hv' : ∫ y, (((2 - 2 * cos (k * y)) / w y : ℝ) : ℂ) ∂μ = ((2 * π * |(k : ℝ)| : ℝ) : ℂ) := by
    rw [← hv k]; exact integral_ofReal
  rw [hv', half, Real.sqrt_sq_eq_abs]
  change _ * e k x = _
  have : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  push_cast; field_simp

end mo_501362_c2_proof

open MeasureTheory Real
open OMA.S_mo_501362_c2
open mo_501362_c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_501362_c2.main := by
  intro c hc
  have h0 : Summable fun k => ‖c k‖ := hc.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
    nlinarith [norm_nonneg (c k), mul_nonneg (sq_nonneg (k : ℝ)) (norm_nonneg (c k))]
  have h1 : Summable fun k : ℤ => |(k : ℝ)| * ‖c k‖ :=
    hc.of_nonneg_of_le (fun _ => by positivity) fun k => by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      nlinarith [sq_abs (k : ℝ), sq_nonneg (|(k : ℝ)| - 1)]
  have h2 : Summable fun k : ℤ => |(k : ℝ)| * (|(k : ℝ)| * ‖c k‖) :=
    hc.of_nonneg_of_le (fun _ => by positivity) fun k => by
      rw [← mul_assoc, abs_mul_abs_self]
      nlinarith [norm_nonneg (c k)]
  have d1 := der h0 h1
  have d2 := der (c := fun k => (k : ℂ) * Complex.I * c k) (by simpa using h1) (by simpa using h2)
  have hd : deriv (fs c) = fs (fun k => (k : ℂ) * Complex.I * c k) := funext fun x => (d1 x).deriv
  refine ⟨fun x => (d1 x).differentiableAt, ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [hd]; exact fun x => (d2 x).differentiableAt
  · rw [hd, (d2 x).deriv, fs, fs, ← tsum_neg]
    refine tsum_congr fun k => ?_
    have : ((Real.sqrt ((k : ℝ) ^ 2) : ℝ) : ℂ) * (Real.sqrt ((k : ℝ) ^ 2) : ℝ) = (k : ℂ) ^ 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sq_nonneg _)]; push_cast; rfl
    simp only [half]
    linear_combination (-(k : ℂ) ^ 2 * c k * Complex.exp (((k * x : ℝ) : ℂ) * Complex.I)) * Complex.I_sq
      - c k * Complex.exp (((k * x : ℝ) : ℂ) * Complex.I) * this
  · exact ker h0 h1 volume (fun y => y ^ 2) (by fun_prop) (fun y => sq_nonneg y) (fun k => (scaled k).1)
      (fun k => (scaled k).2) x
  · exact ker h0 h1 _ (fun y => ‖1 - Complex.exp (y * Complex.I)‖ ^ 2) (by fun_prop)
      (fun y => by positivity)
      (fun k => (circ k).1) (fun k => (circ k).2) x
