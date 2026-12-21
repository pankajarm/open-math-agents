import OMAStatements.S_mo_297180
import Mathlib

namespace OMA.W3051

open Complex OMA.S_mo_297180 Topology

theorem c2 : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (φ : ℂ → E) (z : ℂ),
        kahlerForm (dX φ z) (dY φ z) ≤ energy φ z ∧
        (kahlerForm (dX φ z) (dY φ z) = energy φ z ↔ IsComplexPoint φ z) ∧
        -energy φ z ≤ kahlerForm (dX φ z) (dY φ z) ∧
        (kahlerForm (dX φ z) (dY φ z) = -energy φ z ↔ IsAntiComplexPoint φ z) := by
  intro E _ _ φ z
  set u := dX φ z
  set v := dY φ z
  have hIu : ‖I • u‖ = ‖u‖ := by rw [norm_smul, norm_I, one_mul]
  have hsym : RCLike.re (inner ℂ v (I • u)) = kahlerForm u v := by
    rw [inner_re_symm]; rfl
  have h1 : ‖v - I • u‖ ^ 2 = 2 * (energy φ z - kahlerForm u v) := by
    rw [@norm_sub_sq ℂ, hsym, hIu]; simp only [energy]; ring
  have h2 : ‖v + I • u‖ ^ 2 = 2 * (energy φ z + kahlerForm u v) := by
    rw [@norm_add_sq ℂ, hsym, hIu]; simp only [energy]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg ‖v - I • u‖]
  · constructor
    · intro h
      have : ‖v - I • u‖ ^ 2 = 0 := by rw [h1, h]; ring
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      exact sub_eq_zero.1 (norm_eq_zero.1 this)
    · intro h
      have : v - I • u = 0 := sub_eq_zero.2 h
      have h3 := h1
      rw [this, norm_zero] at h3
      linarith
  · nlinarith [sq_nonneg ‖v + I • u‖]
  · constructor
    · intro h
      have : ‖v + I • u‖ ^ 2 = 0 := by rw [h2, h]; ring
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 this)
    · intro h
      have : v + I • u = 0 := by
        change v = -(I • u) at h
        rw [h, neg_add_cancel]
      have h3 := h2
      rw [this, norm_zero] at h3
      linarith

theorem c1 : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (φ : ℂ → E) (U : Set ℂ), IsOpen U → DifferentiableOn ℂ φ U →
        InnerProductSpace.HarmonicOnNhd φ U ∧ ∀ z ∈ U, IsConformalAt φ z := by
  intro E _ _ _ φ U hU hφ
  refine ⟨fun z hz => (hφ.analyticAt (hU.mem_nhds hz)).harmonicAt, fun z hz => ?_⟩
  have hd : DifferentiableAt ℂ φ z := hφ.differentiableAt (hU.mem_nhds hz)
  have hY : dY φ z = I • dX φ z := (differentiableAt_complex_iff_differentiableAt_real.1 hd).2
  refine ⟨?_, ?_⟩
  · rw [hY, norm_smul, norm_I, one_mul]
  · simp only [metric]
    rw [hY, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [Complex.mul_re, sq]

noncomputable def Lz : ℂ →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun := zzbar
  map_add' x y := by
    ext i; fin_cases i <;> simp [zzbar]
  map_smul' r x := by
    ext i; fin_cases i <;> simp [zzbar]

noncomputable def Lc : ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2) := LinearMap.toContinuousLinearMap Lz

theorem zzbar_eq : zzbar = ⇑Lc := by
  funext z; rfl

theorem fderiv_zzbar (z : ℂ) : fderiv ℝ zzbar z = Lc := by
  rw [zzbar_eq]; exact Lc.fderiv

theorem c5 : (InnerProductSpace.HarmonicOnNhd zzbar Set.univ ∧
      ∀ z : ℂ, IsConformalAt zzbar z ∧ dX zzbar z ≠ 0 ∧
        ¬ IsComplexPoint zzbar z ∧ ¬ IsAntiComplexPoint zzbar z) := by
  have hX : ∀ z, dX zzbar z = zzbar 1 := fun z => by
    simp only [dX, fderiv_zzbar]; rfl
  have hY : ∀ z, dY zzbar z = zzbar I := fun z => by
    simp only [dY, fderiv_zzbar]; rfl
  refine ⟨fun z _ => ?_, fun z => ?_⟩
  · rw [zzbar_eq]
    refine ⟨Lc.contDiff.contDiffAt, Filter.Eventually.of_forall fun x => ?_⟩
    have hD : fderiv ℝ (⇑Lc) = fun _ => Lc := funext fun x => Lc.fderiv
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp [iteratedFDeriv_two_apply, hD]
  · simp only [IsConformalAt, IsComplexPoint, IsAntiComplexPoint, hX, hY]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [zzbar, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    · simp [metric, zzbar, PiLp.inner_apply, Fin.sum_univ_two]
    · intro h
      have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
      simp [zzbar] at this
    · intro h
      have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) h
      simp [zzbar, Complex.ext_iff] at this
      norm_num at this
    · intro h
      have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
      simp [zzbar, Complex.ext_iff] at this
      norm_num at this

theorem alg4 (a b : ℂ) (h1 : ‖a‖ = ‖b‖) (h2 : (inner ℂ a b).re = 0) :
    b = I * a ∨ b = -(I * a) := by
  have hn : a.re ^ 2 + a.im ^ 2 = b.re ^ 2 + b.im ^ 2 := by
    have := congrArg (· ^ 2) h1
    simp only [Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith [this]
  have hi : a.re * b.re + a.im * b.im = 0 := by
    have := h2
    simp [Complex.mul_re] at this
    linarith
  have key : ((b.re + a.im) ^ 2 + (b.im - a.re) ^ 2) * ((b.re - a.im) ^ 2 + (b.im + a.re) ^ 2)
      = 0 := by
    linear_combination (a.re ^ 2 + a.im ^ 2 - (b.re ^ 2 + b.im ^ 2)) * hn
      + 4 * (a.re * b.re + a.im * b.im) * hi
  rcases mul_eq_zero.1 key with h | h
  · left
    have e1 : b.re + a.im = 0 := by nlinarith [sq_nonneg (b.re + a.im), sq_nonneg (b.im - a.re)]
    have e2 : b.im - a.re = 0 := by nlinarith [sq_nonneg (b.re + a.im), sq_nonneg (b.im - a.re)]
    apply Complex.ext <;> simp <;> linarith
  · right
    have e1 : b.re - a.im = 0 := by nlinarith [sq_nonneg (b.re - a.im), sq_nonneg (b.im + a.re)]
    have e2 : b.im + a.re = 0 := by nlinarith [sq_nonneg (b.re - a.im), sq_nonneg (b.im + a.re)]
    apply Complex.ext <;> simp <;> linarith

theorem c4 : ∀ (f : ℂ → ℂ) (U : Set ℂ), IsOpen U → IsPreconnected U → ContDiffOn ℝ 1 f U →
        (∀ z ∈ U, IsConformalAt f z ∧ dX f z ≠ 0) →
        DifferentiableOn ℂ f U ∨ DifferentiableOn ℂ (fun z => (starRingEnd ℂ) (f z)) U := by
  intro f U hU hUc hf hconf
  have hdiff : ∀ z ∈ U, DifferentiableAt ℝ f z := fun z hz =>
    (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hcont : ContinuousOn (fun z => fderiv ℝ f z) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hXc : ContinuousOn (fun z => dX f z) U := hcont.clm_apply continuousOn_const
  have hYc : ContinuousOn (fun z => dY f z) U := hcont.clm_apply continuousOn_const
  have hcase : ∀ z ∈ U, dY f z = I * dX f z ∨ dY f z = -(I * dX f z) := fun z hz =>
    alg4 _ _ (hconf z hz).1.1 (hconf z hz).1.2
  set k : ℂ → ℝ := fun z => (dX f z).re * (dY f z).im - (dX f z).im * (dY f z).re with hk
  have hkc : ContinuousOn k U := by
    simp only [hk]
    have h1 : ContinuousOn (fun z => (dX f z).re) U := Complex.continuous_re.comp_continuousOn hXc
    have h2 : ContinuousOn (fun z => (dX f z).im) U := Complex.continuous_im.comp_continuousOn hXc
    have h3 : ContinuousOn (fun z => (dY f z).re) U := Complex.continuous_re.comp_continuousOn hYc
    have h4 : ContinuousOn (fun z => (dY f z).im) U := Complex.continuous_im.comp_continuousOn hYc
    exact (h1.mul h4).sub (h2.mul h3)
  have hpos : ∀ z ∈ U, 0 < (dX f z).re ^ 2 + (dX f z).im ^ 2 := by
    intro z hz
    have hne := (hconf z hz).2
    rcases (Complex.ext_iff.not.1 hne : ¬ _) |> not_and_or.1 with h | h
    · simp only [Complex.zero_re] at h
      positivity
    · simp only [Complex.zero_im] at h
      positivity
  have hkpos : ∀ z ∈ U, dY f z = I * dX f z → 0 < k z := by
    intro z hz h
    simp only [hk, h, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    nlinarith [hpos z hz]
  have hkneg : ∀ z ∈ U, dY f z = -(I * dX f z) → k z < 0 := by
    intro z hz h
    simp only [hk, h, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    nlinarith [hpos z hz]
  have hall : (∀ z ∈ U, dY f z = I * dX f z) ∨ (∀ z ∈ U, dY f z = -(I * dX f z)) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨z₁, hz₁, h₁⟩, ⟨z₂, hz₂, h₂⟩⟩ := hcon
    have a1 : dY f z₁ = -(I * dX f z₁) := (hcase z₁ hz₁).resolve_left h₁
    have a2 : dY f z₂ = I * dX f z₂ := (hcase z₂ hz₂).resolve_right h₂
    have hmem : (0 : ℝ) ∈ Set.Icc (k z₁) (k z₂) :=
      ⟨(hkneg z₁ hz₁ a1).le, (hkpos z₂ hz₂ a2).le⟩
    obtain ⟨w, hw, hw0⟩ := hUc.intermediate_value hz₁ hz₂ hkc hmem
    rcases hcase w hw with h | h
    · exact (hkpos w hw h).ne' hw0
    · exact (hkneg w hw h).ne hw0
  rcases hall with h | h
  · left
    intro z hz
    refine (differentiableAt_complex_iff_differentiableAt_real.2 ⟨hdiff z hz, ?_⟩).differentiableWithinAt
    exact h z hz
  · right
    intro z hz
    have hd : HasFDerivAt (fun z => (starRingEnd ℂ) (f z))
        ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z)) z :=
      conjCLE.hasFDerivAt.comp z (hdiff z hz).hasFDerivAt
    refine (differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hd.differentiableAt, ?_⟩).differentiableWithinAt
    rw [hd.fderiv]
    have hz' : fderiv ℝ f z I = -(I * fderiv ℝ f z 1) := h z hz
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, hz',
      map_neg, map_mul, conj_I, smul_eq_mul]
    ring

theorem cplx_iff {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (φ : ℂ → E) (z : ℂ) :
    IsComplexPoint φ z ↔ dX φ z + I • dY φ z = 0 := by
  unfold IsComplexPoint
  constructor
  · intro h
    rw [h, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]
  · intro h
    have h' : I • (dX φ z + I • dY φ z) = 0 := by rw [h, smul_zero]
    rw [smul_add, smul_smul, I_mul_I, neg_one_smul] at h'
    exact (add_neg_eq_zero.1 h').symm

theorem keyG {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (φ : ℂ → E) (w : ℂ)
    (hφ : InnerProductSpace.HarmonicAt φ ((starRingEnd ℂ) w)) :
    DifferentiableAt ℂ (fun w => fderiv ℝ φ ((starRingEnd ℂ) w) 1
      + I • fderiv ℝ φ ((starRingEnd ℂ) w) I) w := by
  have h2 : ContDiffAt ℝ 2 φ ((starRingEnd ℂ) w) := hφ.1
  have hDd : DifferentiableAt ℝ (fderiv ℝ φ) ((starRingEnd ℂ) w) :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD := hDd.hasFDerivAt
  have hg := (hD.clm_apply (hasFDerivAt_const (1 : ℂ) ((starRingEnd ℂ) w))).add
    ((hD.clm_apply (hasFDerivAt_const I ((starRingEnd ℂ) w))).const_smul I)
  have hG : HasFDerivAt (fun w => fderiv ℝ φ ((starRingEnd ℂ) w) 1
      + I • fderiv ℝ φ ((starRingEnd ℂ) w) I) _ w := hg.comp w (conjCLE : ℂ ≃L[ℝ] ℂ).hasFDerivAt
  have hsym : fderiv ℝ (fderiv ℝ φ) ((starRingEnd ℂ) w) 1 I
      = fderiv ℝ (fderiv ℝ φ) ((starRingEnd ℂ) w) I 1 := h2.isSymmSndFDerivAt (by simp) 1 I
  have hlap := hφ.2.eq_of_nhds
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at hlap
  have hII : fderiv ℝ (fderiv ℝ φ) ((starRingEnd ℂ) w) I I
      = -fderiv ℝ (fderiv ℝ φ) ((starRingEnd ℂ) w) 1 1 := eq_neg_of_add_eq_zero_right hlap
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hG.differentiableAt, ?_⟩
  rw [hG.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, conj_I,
    map_one, map_neg, add_apply, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.flip_apply, smul_apply,
    zero_add, hII, hsym, smul_add, smul_smul, I_mul_I, neg_one_smul, smul_neg]
  abel

theorem c3 : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (φ : ℂ → E) (U : Set ℂ),
        IsOpen U → IsPreconnected U → InnerProductSpace.HarmonicOnNhd φ U →
        ((∃ z₀ ∈ U, ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, IsComplexPoint φ z) →
          DifferentiableOn ℂ φ U) ∧
        ((∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ DifferentiableOn ℂ φ V) →
          DifferentiableOn ℂ φ U) := by
  intro E _ _ φ U hU hUc hφ
  have first : (∃ z₀ ∈ U, ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, IsComplexPoint φ z) →
      DifferentiableOn ℂ φ U := by
    rintro ⟨z₀, hz₀, hfreq⟩
    let H : ℂ → UniformSpace.Completion E := fun w =>
      (UniformSpace.Completion.toComplL : E →L[ℂ] UniformSpace.Completion E)
        (fderiv ℝ φ ((starRingEnd ℂ) w) 1 + I • fderiv ℝ φ ((starRingEnd ℂ) w) I)
    let S : Set ℂ := (starRingEnd ℂ) ⁻¹' U
    have hSo : IsOpen S := hU.preimage Complex.continuous_conj
    have hSc : IsPreconnected S := by
      have hS : S = (starRingEnd ℂ) '' U := by
        ext w
        simp only [S, Set.mem_preimage, Set.mem_image]
        constructor
        · intro hw
          exact ⟨(starRingEnd ℂ) w, hw, conj_conj w⟩
        · rintro ⟨x, hx, rfl⟩
          rwa [conj_conj]
      rw [hS]
      exact hUc.image _ Complex.continuous_conj.continuousOn
    have hH : DifferentiableOn ℂ H S := fun w hw =>
      ((UniformSpace.Completion.toComplL : E →L[ℂ] UniformSpace.Completion E).differentiableAt.comp
        w (keyG φ w (hφ _ hw))).differentiableWithinAt
    have hA : AnalyticOnNhd ℂ H S := hH.analyticOnNhd hSo
    have hz₀S : (starRingEnd ℂ) z₀ ∈ S := by
      simp only [S, Set.mem_preimage, conj_conj]; exact hz₀
    have ht : Filter.Tendsto (starRingEnd ℂ) (𝓝[≠] z₀) (𝓝[≠] ((starRingEnd ℂ) z₀)) := by
      refine Complex.continuous_conj.continuousWithinAt.tendsto_nhdsWithin ?_
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
      intro h
      apply hx
      simpa using congrArg (starRingEnd ℂ) h
    have hfr : ∃ᶠ w in 𝓝[≠] ((starRingEnd ℂ) z₀), H w = 0 := by
      refine ht.frequently (hfreq.mono fun x hx => ?_)
      have h0 := (cplx_iff φ x).1 hx
      simp only [H, conj_conj]
      simp only [dX, dY] at h0
      rw [h0, map_zero]
    have hzero := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero hSc hz₀S hfr
    intro z hz
    have hz' : (starRingEnd ℂ) z ∈ S := by
      simp only [S, Set.mem_preimage, conj_conj]; exact hz
    have h0 : H ((starRingEnd ℂ) z) = 0 := hzero hz'
    simp only [H, conj_conj, UniformSpace.Completion.coe_toComplL] at h0
    have hG0 : fderiv ℝ φ z 1 + I • fderiv ℝ φ z I = 0 := by
      apply UniformSpace.Completion.coe_injective E
      rw [h0, UniformSpace.Completion.coe_zero]
    have hcp : IsComplexPoint φ z := (cplx_iff φ z).2 hG0
    have hdR : DifferentiableAt ℝ φ z := (hφ z hz).1.differentiableAt (by norm_num)
    exact (differentiableAt_complex_iff_differentiableAt_real.2 ⟨hdR, hcp⟩).differentiableWithinAt
  refine ⟨first, ?_⟩
  rintro ⟨V, hVo, ⟨z₀, hz₀⟩, hVU, hV⟩
  apply first
  refine ⟨z₀, hVU hz₀, ?_⟩
  have hev : ∀ᶠ z in 𝓝 z₀, IsComplexPoint φ z := by
    filter_upwards [hVo.mem_nhds hz₀] with z hz
    exact (differentiableAt_complex_iff_differentiableAt_real.1
      (hV.differentiableAt (hVo.mem_nhds hz))).2
  exact (Filter.Eventually.filter_mono nhdsWithin_le_nhds hev).frequently

end OMA.W3051

theorem OMA.solution : type_of% @OMA.S_mo_297180.main :=
  ⟨OMA.W3051.c1, OMA.W3051.c2, OMA.W3051.c3, OMA.W3051.c4, OMA.W3051.c5⟩
