import OMAStatements.S_mo_439931
import Mathlib

namespace OMA.W3003

open MeasureTheory Filter Topology Metric

theorem norm_cexp_le (s : ℂ) (l B r : ℝ) (hl : |l| ≤ B) (hs : ‖s‖ ≤ r) (hr : 0 ≤ r) :
    ‖Complex.exp (-s * (l : ℂ))‖ ≤ Real.exp (r * B) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have h1 : (-s * (l : ℂ)).re = -s.re * l := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  rw [h1]
  calc -s.re * l ≤ |-s.re * l| := le_abs_self _
    _ = |s.re| * |l| := by rw [abs_mul, abs_neg]
    _ ≤ r * B := mul_le_mul ((Complex.abs_re_le_norm s).trans hs) hl (abs_nonneg _) hr

theorem entire_param {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ : Measure α) {K S : Set α} (hK : IsCompact K)
    (hKμ : μ K < ⊤) (hS : MeasurableSet S) (hSK : S ⊆ K) {L : α → ℝ} {G : α → ℂ}
    (hL : Continuous L) (hG : Continuous G) :
    Differentiable ℂ (fun s : ℂ => ∫ x in S, Complex.exp (-s * (L x : ℂ)) * G x ∂μ) := by
  intro s0
  obtain ⟨BL, hBL⟩ := hK.exists_bound_of_continuousOn hL.continuousOn
  obtain ⟨BG, hBG⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  have : IsFiniteMeasure (μ.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono hSK) hKμ⟩
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable
      (fun x => Complex.exp (-s * (L x : ℂ)) * G x) (μ.restrict S) := fun s =>
    (by fun_prop : Continuous fun x => Complex.exp (-s * (L x : ℂ)) * G x).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable
      (fun x => Complex.exp (-s0 * (L x : ℂ)) * (-1 * (L x : ℂ)) * G x) (μ.restrict S) :=
    (by fun_prop : Continuous fun x =>
      Complex.exp (-s0 * (L x : ℂ)) * (-1 * (L x : ℂ)) * G x).aestronglyMeasurable
  have hae : ∀ᵐ x ∂(μ.restrict S), x ∈ K := (ae_restrict_mem hS).mono fun x hx => hSK hx
  have hint : Integrable (fun x => Complex.exp (-s0 * (L x : ℂ)) * G x) (μ.restrict S) := by
    refine Integrable.of_bound (hmeas s0) (Real.exp (‖s0‖ * BL) * BG) ?_
    filter_upwards [hae] with x hx
    have h1 := hBL x hx
    have h2 := hBG x hx
    rw [Real.norm_eq_abs] at h1
    rw [norm_mul]
    exact mul_le_mul (norm_cexp_le s0 (L x) BL ‖s0‖ h1 le_rfl (norm_nonneg _)) h2
      (norm_nonneg _) (Real.exp_pos _).le
  have hbound : ∀ᵐ x ∂(μ.restrict S), ∀ s ∈ ball s0 1,
      ‖Complex.exp (-s * (L x : ℂ)) * (-1 * (L x : ℂ)) * G x‖ ≤
        Real.exp ((‖s0‖ + 1) * BL) * BL * BG := by
    filter_upwards [hae] with x hx
    intro s hs
    have h1 := hBL x hx
    have h2 := hBG x hx
    rw [Real.norm_eq_abs] at h1
    have hs' : ‖s‖ ≤ ‖s0‖ + 1 := by
      rw [mem_ball_iff_norm] at hs
      have := norm_sub_norm_le s s0
      linarith
    have h3 : ‖(-1 * (L x : ℂ))‖ ≤ BL := by
      rw [norm_mul, norm_neg, norm_one, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact h1
    rw [norm_mul, norm_mul]
    have hBL0 : 0 ≤ BL := (abs_nonneg _).trans h1
    exact mul_le_mul (mul_le_mul (norm_cexp_le s (L x) BL _ h1 hs' (by positivity)) h3
      (norm_nonneg _) (Real.exp_pos _).le) h2 (norm_nonneg _)
      (mul_nonneg (Real.exp_pos _).le hBL0)
  have hdiff : ∀ᵐ x ∂(μ.restrict S), ∀ s ∈ ball s0 1,
      HasDerivAt (fun s => Complex.exp (-s * (L x : ℂ)) * G x)
        (Complex.exp (-s * (L x : ℂ)) * (-1 * (L x : ℂ)) * G x) s := by
    refine Eventually.of_forall fun x s _ => ?_
    exact ((((hasDerivAt_id' s).neg).mul_const (L x : ℂ)).cexp).mul_const (G x)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict S)
    (F := fun s x => Complex.exp (-s * (L x : ℂ)) * G x)
    (F' := fun s x => Complex.exp (-s * (L x : ℂ)) * (-1 * (L x : ℂ)) * G x)
    (x₀ := s0) (ball_mem_nhds s0 one_pos) (Eventually.of_forall hmeas) hint hmeas' hbound
    (integrable_const _) hdiff
  exact key.2.differentiableAt

theorem ultra_max {F : Type*} [NormedField F] [IsUltrametricDist F] (x a b c d : F)
    (h : max ‖c‖ ‖d‖ < ‖x‖ * max ‖a‖ ‖b‖) :
    max ‖x * a + c‖ ‖x * b + d‖ = ‖x‖ * max ‖a‖ ‖b‖ := by
  have hc : ‖c‖ < ‖x‖ * max ‖a‖ ‖b‖ := lt_of_le_of_lt (le_max_left _ _) h
  have hd : ‖d‖ < ‖x‖ * max ‖a‖ ‖b‖ := lt_of_le_of_lt (le_max_right _ _) h
  have ha : ‖x * a‖ ≤ ‖x‖ * max ‖a‖ ‖b‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
  have hb : ‖x * b‖ ≤ ‖x‖ * max ‖a‖ ‖b‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
  have u1 : ‖x * a + c‖ ≤ ‖x‖ * max ‖a‖ ‖b‖ :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hc.le)
  have u2 : ‖x * b + d‖ ≤ ‖x‖ * max ‖a‖ ‖b‖ :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb hd.le)
  apply le_antisymm (max_le u1 u2)
  rcases le_total ‖b‖ ‖a‖ with hab | hab
  · have e : ‖x * a‖ = ‖x‖ * max ‖a‖ ‖b‖ := by rw [norm_mul, max_eq_left hab]
    have : ‖x * a + c‖ = ‖x * a‖ := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [e]; exact ne_of_gt hc)]
      exact max_eq_left (by rw [e]; exact hc.le)
    rw [← e, ← this]
    exact le_max_left _ _
  · have e : ‖x * b‖ = ‖x‖ * max ‖a‖ ‖b‖ := by rw [norm_mul, max_eq_right hab]
    have : ‖x * b + d‖ = ‖x * b‖ := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [e]; exact ne_of_gt hd)]
      exact max_eq_left (by rw [e]; exact hd.le)
    rw [← e, ← this]
    exact le_max_right _ _

def kk {F : Type*} [Field F] (e : F) : OMA.S_mo_439931.G F :=
  ⟨!![0, -1; 1, e], by simp [Matrix.det_fin_two]⟩

theorem lower_eq {F : Type*} [Field F] (x : F) (hx : x ≠ 0) :
    OMA.S_mo_439931.lower x = OMA.S_mo_439931.upper (Units.mk0 x hx)⁻¹ 1 * kk x⁻¹ := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_439931.lower, OMA.S_mo_439931.upper, kk, Matrix.mul_apply, Fin.sum_univ_two, hx]

theorem section_lower {F : Type*} [NormedField F] {χ : Fˣ →* ℂˣ} {f : OMA.S_mo_439931.G F → ℂ}
    (hf : OMA.S_mo_439931.IsSection χ f) (x : F) (hx : x ≠ 0) (h : OMA.S_mo_439931.G F) :
    f (OMA.S_mo_439931.lower x * h) =
      ((‖x‖⁻¹ : ℝ) : ℂ) * ((χ (Units.mk0 x hx)⁻¹ : ℂˣ) : ℂ) * f (kk x⁻¹ * h) := by
  rw [lower_eq x hx, mul_assoc, hf.2]
  simp [norm_inv]

theorem rowNorm_lower {F : Type*} [NormedField F] (x : F) (h : OMA.S_mo_439931.G F) :
    OMA.S_mo_439931.rowNorm (OMA.S_mo_439931.lower x * h) =
      max ‖x * h 0 0 + h 1 0‖ ‖x * h 0 1 + h 1 1‖ := by
  unfold OMA.S_mo_439931.rowNorm
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [OMA.S_mo_439931.lower, Matrix.mul_apply, Fin.sum_univ_two]

theorem rowNorm_pos {F : Type*} [NormedField F] (h : OMA.S_mo_439931.G F) :
    0 < OMA.S_mo_439931.rowNorm h := by
  unfold OMA.S_mo_439931.rowNorm
  by_contra hc
  push Not at hc
  have h1 : h 1 0 = 0 := norm_le_zero_iff.mp (le_trans (le_max_left _ _) hc)
  have h2 : h 1 1 = 0 := norm_le_zero_iff.mp (le_trans (le_max_right _ _) hc)
  have hd := h.2
  rw [Matrix.det_fin_two] at hd
  simp [h1, h2] at hd

theorem top_pos {F : Type*} [NormedField F] (h : OMA.S_mo_439931.G F) :
    0 < max ‖h 0 0‖ ‖h 0 1‖ := by
  by_contra hc
  push Not at hc
  have h1 : h 0 0 = 0 := norm_le_zero_iff.mp (le_trans (le_max_left _ _) hc)
  have h2 : h 0 1 = 0 := norm_le_zero_iff.mp (le_trans (le_max_right _ _) hc)
  have hd := h.2
  rw [Matrix.det_fin_two] at hd
  simp [h1, h2] at hd

theorem cont_kk_mul {F : Type*} [NormedField F] (g : OMA.S_mo_439931.G F) :
    Continuous (fun e : F => kk e * g) := by
  have : Continuous (fun e : F => kk e) := by
    apply continuous_induced_rng.2
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [kk] <;> fun_prop
  exact this.mul continuous_const

theorem cont_lower_mul {F : Type*} [NormedField F] (g : OMA.S_mo_439931.G F) :
    Continuous (fun x : F => OMA.S_mo_439931.lower x * g) := by
  have : Continuous (fun x : F => OMA.S_mo_439931.lower x) := by
    apply continuous_induced_rng.2
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_439931.lower] <;> fun_prop
  exact this.mul continuous_const

theorem cont_rowNorm {F : Type*} [NormedField F] :
    Continuous (OMA.S_mo_439931.rowNorm : OMA.S_mo_439931.G F → ℝ) := by
  unfold OMA.S_mo_439931.rowNorm
  fun_prop

theorem aux.{u} : type_of% @OMA.S_mo_439931.main.{u} := by
  intro F _ _ _ _ _ μ _ ρ hq hscale χ hχ sameBorel
  set q : ℝ := ‖(ρ : F)‖ with hqdef
  have hq0 : 0 < q := by linarith
  have hρ0 : (ρ : F) ≠ 0 := ρ.ne_zero
  set c : ℂ := ((χ ρ⁻¹ : ℂˣ) : ℂ) with hcdef
  have hqq : (q : ℂ) * ((q⁻¹ : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_inv]
    exact mul_inv_cancel₀ (by exact_mod_cast hq0.ne')
  refine ⟨1 - Polynomial.C c * Polynomial.X, ?_, ?_⟩
  · intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
  intro f hf g
  have heval : ∀ s, (1 - Polynomial.C c * Polynomial.X).eval (OMA.S_mo_439931.parameter q s) =
      1 - c * OMA.S_mo_439931.parameter q s := by
    intro s; simp
  have hpar : Differentiable ℂ (fun s => OMA.S_mo_439931.parameter q s) := by
    unfold OMA.S_mo_439931.parameter; fun_prop
  cases sameBorel
  · -- the opposite Borel: the intertwining integral
    set M : ℝ := max ‖g 0 0‖ ‖g 0 1‖ with hMdef
    set N : ℝ := max ‖g 1 0‖ ‖g 1 1‖ with hNdef
    have hM : 0 < M := top_pos g
    have hopen : IsOpen ((fun e : F => kk e * g) ⁻¹' {h | f h = f (kk 0 * g)}) :=
      (hf.1.isOpen_fiber _).preimage (cont_kk_mul g)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 rfl
    set R : ℝ := max (N / M) (1 / δ) with hRdef
    have hR : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have tail : ∀ x : F, R < ‖x‖ → ∀ hx : x ≠ 0, ∀ s : ℂ,
        OMA.S_mo_439931.twist f s (OMA.S_mo_439931.lower x * g) =
          Complex.exp (-s * (Real.log (‖x‖ * M) : ℂ)) *
            (((‖x‖⁻¹ : ℝ) : ℂ) * ((χ (Units.mk0 x hx)⁻¹ : ℂˣ) : ℂ) * f (kk 0 * g)) := by
      intro x hxR hx s
      unfold OMA.S_mo_439931.twist
      have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
      have h1 : OMA.S_mo_439931.rowNorm (OMA.S_mo_439931.lower x * g) = ‖x‖ * M := by
        rw [rowNorm_lower]
        apply ultra_max
        have : N / M < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) hxR
        rw [div_lt_iff₀ hM] at this
        exact this
      have h2 : f (kk x⁻¹ * g) = f (kk 0 * g) := by
        have hmem : x⁻¹ ∈ ball (0 : F) δ := by
          rw [mem_ball_zero_iff, norm_inv]
          have : 1 / δ < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) hxR
          rw [one_div] at this
          exact (inv_lt_comm₀ hxpos hδ).2 this
        exact hball hmem
      rw [h1, section_lower hf x hx g, h2]
    have rel : ∀ y : F, R < ‖y‖ → ∀ s : ℂ,
        OMA.S_mo_439931.twist f s (OMA.S_mo_439931.lower ((ρ : F) * y) * g) =
          ((q⁻¹ : ℝ) : ℂ) * c * OMA.S_mo_439931.parameter q s *
            OMA.S_mo_439931.twist f s (OMA.S_mo_439931.lower y * g) := by
      intro y hy s
      have hypos : 0 < ‖y‖ := hR.trans hy
      have hy0 : y ≠ 0 := norm_pos_iff.1 hypos
      have hρy0 : (ρ : F) * y ≠ 0 := mul_ne_zero hρ0 hy0
      have hnorm : ‖(ρ : F) * y‖ = q * ‖y‖ := by rw [norm_mul, ← hqdef]
      have hρy : R < ‖(ρ : F) * y‖ := by rw [hnorm]; nlinarith
      rw [tail _ hρy hρy0, tail _ hy hy0]
      have hu : Units.mk0 ((ρ : F) * y) hρy0 = ρ * Units.mk0 y hy0 := Units.ext (by simp)
      have hχ' : ((χ (Units.mk0 ((ρ : F) * y) hρy0)⁻¹ : ℂˣ) : ℂ) =
          c * ((χ (Units.mk0 y hy0)⁻¹ : ℂˣ) : ℂ) := by
        rw [hu, mul_inv, map_mul, Units.val_mul]
      have hlog : Real.log (q * ‖y‖ * M) = Real.log q + Real.log (‖y‖ * M) := by
        rw [mul_assoc, Real.log_mul hq0.ne' (by positivity)]
      rw [hχ', hnorm, hlog]
      unfold OMA.S_mo_439931.parameter
      rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_inv, Complex.ofReal_mul]
      ring
    set P : Set F := closedBall (0 : F) R with hPdef
    have hPm : MeasurableSet P := measurableSet_closedBall
    have hPc : IsCompact P := isCompact_closedBall 0 R
    have hcl : Continuous fun x : F => OMA.S_mo_439931.lower x * g := cont_lower_mul g
    have hcl2 : Continuous fun y : F => OMA.S_mo_439931.lower ((ρ : F) * y) * g :=
      hcl.comp (continuous_const.mul continuous_id)
    have hC1 : Differentiable ℂ (fun s : ℂ => ∫ x in P,
        Complex.exp (-s * (Real.log (OMA.S_mo_439931.rowNorm
          (OMA.S_mo_439931.lower x * g)) : ℂ)) * f (OMA.S_mo_439931.lower x * g) ∂μ) :=
      entire_param μ hPc hPc.measure_lt_top hPm subset_rfl
        ((cont_rowNorm.comp hcl).log fun x => (rowNorm_pos _).ne')
        (hf.1.continuous.comp hcl)
    have hC2 : Differentiable ℂ (fun s : ℂ => ∫ y in P,
        Complex.exp (-s * (Real.log (OMA.S_mo_439931.rowNorm
          (OMA.S_mo_439931.lower ((ρ : F) * y) * g)) : ℂ)) *
            f (OMA.S_mo_439931.lower ((ρ : F) * y) * g) ∂μ) :=
      entire_param μ hPc hPc.measure_lt_top hPm subset_rfl
        ((cont_rowNorm.comp hcl2).log fun x => (rowNorm_pos _).ne')
        (hf.1.continuous.comp hcl2)
    refine ⟨fun s => (q : ℂ) * (∫ y in P,
        OMA.S_mo_439931.twist f s (OMA.S_mo_439931.lower ((ρ : F) * y) * g) ∂μ) -
        c * OMA.S_mo_439931.parameter q s *
          ∫ x in P, OMA.S_mo_439931.twist f s (OMA.S_mo_439931.lower x * g) ∂μ, ?_, ?_⟩
    · exact ((differentiable_const _).mul hC2).sub (((differentiable_const _).mul hpar).mul hC1)
    intro s hint
    have hint' := hint rfl
    rw [heval, if_neg Bool.false_ne_true]
    dsimp only
    have hme : MeasurableEmbedding (fun x : F => (ρ : F) * x) := measurableEmbedding_mulLeft₀ hρ0
    have hscal : ∫ x, OMA.S_mo_439931.twist f s (OMA.S_mo_439931.lower x * g) ∂μ =
        (q : ℂ) * ∫ y, OMA.S_mo_439931.twist f s
          (OMA.S_mo_439931.lower ((ρ : F) * y) * g) ∂μ := by
      have := hme.integral_map
        (fun x => OMA.S_mo_439931.twist f s (OMA.S_mo_439931.lower x * g)) (μ := μ)
      rw [hscale, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 hq0.le)] at this
      rw [← this, Complex.real_smul, ← mul_assoc, hqq, one_mul]
    have hψint : Integrable (fun y => OMA.S_mo_439931.twist f s
        (OMA.S_mo_439931.lower ((ρ : F) * y) * g)) μ := by
      have : Integrable (fun x => OMA.S_mo_439931.twist f s (OMA.S_mo_439931.lower x * g))
          (μ.map (fun x : F => (ρ : F) * x)) := by
        rw [hscale]; exact hint'.smul_measure ENNReal.ofReal_ne_top
      exact (hme.integrable_map_iff).1 this
    have h1 := integral_add_compl hPm hint'
    have h2 := integral_add_compl hPm hψint
    have h3 : ∫ y in Pᶜ, OMA.S_mo_439931.twist f s
          (OMA.S_mo_439931.lower ((ρ : F) * y) * g) ∂μ =
        ((q⁻¹ : ℝ) : ℂ) * c * OMA.S_mo_439931.parameter q s *
          ∫ y in Pᶜ, OMA.S_mo_439931.twist f s (OMA.S_mo_439931.lower y * g) ∂μ := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun hPm.compl
      intro y hy
      have : R < ‖y‖ := by
        simpa [hPdef, mem_closedBall, dist_zero_right, not_le] using hy
      exact rel y this s
    linear_combination (q : ℂ) * h2 - hscal - (q : ℂ) * h3 -
      c * OMA.S_mo_439931.parameter q s *
        (∫ y in Pᶜ, OMA.S_mo_439931.twist f s (OMA.S_mo_439931.lower y * g) ∂μ) * hqq -
      c * OMA.S_mo_439931.parameter q s * h1
  · -- the same Borel: evaluation
    refine ⟨fun s => (1 - c * OMA.S_mo_439931.parameter q s) * OMA.S_mo_439931.twist f s g,
      ?_, fun s _ => ?_⟩
    · refine ((differentiable_const _).sub ((differentiable_const _).mul hpar)).mul ?_
      unfold OMA.S_mo_439931.twist
      fun_prop
    · rw [heval, if_pos rfl]

end OMA.W3003

theorem OMA.solution : type_of% @OMA.S_mo_439931.main := OMA.W3003.aux
