import OMAStatements.S_mo_364941
import Mathlib

namespace OMA.W3019

open MeasureTheory Filter Topology FourierTransform Laplacian OMA.S_mo_364941
open scoped SchwartzMap ENNReal

variable {n : ℕ}

noncomputable def mr (n : ℕ) (x : Rn n) : ℝ := (1 + ‖(2 * Real.pi) • x‖ ^ 2) ^ (-1 : ℝ)

lemma mr_eq (x : Rn n) : mr n x = 1 / (1 + 4 * Real.pi ^ 2 * ‖x‖ ^ 2) := by
  rw [mr, Real.rpow_neg_one, norm_smul, mul_pow, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  ring

lemma mr_pos (x : Rn n) : 0 < mr n x := by
  rw [mr_eq]; positivity

lemma mr_le_one (x : Rn n) : mr n x ≤ 1 := by
  rw [mr_eq, div_le_one (by positivity)]
  have : 0 ≤ 4 * Real.pi ^ 2 * ‖x‖ ^ 2 := by positivity
  linarith

lemma mr_inv (x : Rn n) : 1 / mr n x - 1 = 4 * Real.pi ^ 2 * ‖x‖ ^ 2 := by
  rw [mr_eq, one_div_one_div]; ring

lemma mr_tgR : (fun x : Rn n => mr n x).HasTemperateGrowth := by
  have h1 := Function.hasTemperateGrowth_one_add_norm_sq_rpow (Rn n) (-1 : ℝ)
  have h2 : (fun x : Rn n => (2 * Real.pi) • x).HasTemperateGrowth :=
    ((2 * Real.pi) • ContinuousLinearMap.id ℝ (Rn n)).hasTemperateGrowth
  exact h1.comp h2

lemma mr_tg : (fun x : Rn n => (mr n x : ℂ)).HasTemperateGrowth :=
  Function.HasTemperateGrowth.comp Function.Complex.hasTemperateGrowth_ofReal mr_tgR

lemma mr_cont : Continuous (fun x : Rn n => mr n x) := mr_tgR.1.continuous

noncomputable def hC (n : ℕ) (x : Rn n) : ℂ := ((1 + 4 * Real.pi ^ 2 * ‖x‖ ^ 2 : ℝ) : ℂ)

lemma hC_tg : (fun x : Rn n => hC n x).HasTemperateGrowth := by
  unfold hC; fun_prop

lemma mr_hC (x : Rn n) : (mr n x : ℂ) * hC n x = 1 := by
  rw [hC, mr_eq, ← Complex.ofReal_mul, div_mul_cancel₀ _ (by positivity)]
  simp


noncomputable def Mop (φ : Lp ℂ ∞ (volume : Measure (Rn n))) : L2 n →L[ℂ] L2 n :=
  LinearMap.mkContinuous
    { toFun := fun f => (φ • f : L2 n)
      map_add' := fun f g => Lp.add_smul φ f g
      map_smul' := fun c f => (Lp.smul_comm c φ f).symm }
    ‖φ‖ (fun f => Lp.norm_smul_le φ f)

noncomputable def Psi (φ : Lp ℂ ∞ (volume : Measure (Rn n))) : L2 n →L[ℂ] L2 n :=
  (Lp.fourierTransformₗᵢ (Rn n) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L Mop φ ∘L
    (Lp.fourierTransformₗᵢ (Rn n) ℂ).toContinuousLinearEquiv.toContinuousLinearMap

lemma Psi_apply (φ : Lp ℂ ∞ (volume : Measure (Rn n))) (f : L2 n) :
    Psi φ f = 𝓕⁻ (φ • 𝓕 f : L2 n) := rfl

lemma fourier_Psi (φ : Lp ℂ ∞ (volume : Measure (Rn n))) (f : L2 n) :
    𝓕 (Psi φ f) = (φ • 𝓕 f : L2 n) := by
  rw [Psi_apply, fourier_fourierInv_eq]

lemma memF (F : ℝ → ℂ) (hF : ContinuousOn F (Set.Icc 0 1)) :
    MemLp (fun x : Rn n => F (mr n x)) ∞ volume := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hF).isBounded.exists_norm_le
  have hc : Continuous (fun x : Rn n => F (mr n x)) :=
    hF.comp_continuous mr_cont (fun x => ⟨(mr_pos x).le, mr_le_one x⟩)
  exact memLp_top_of_bound hc.aestronglyMeasurable C
    (Eventually.of_forall fun x => hC _ ⟨mr n x, ⟨(mr_pos x).le, mr_le_one x⟩, rfl⟩)

noncomputable def phiF (F : ℝ → ℂ) (hF : ContinuousOn F (Set.Icc 0 1)) :
    Lp ℂ ∞ (volume : Measure (Rn n)) := (memF F hF).toLp _

noncomputable def PsiF (n : ℕ) (F : ℝ → ℂ) (hF : ContinuousOn F (Set.Icc 0 1)) :
    L2 n →L[ℂ] L2 n := Psi (phiF (n := n) F hF)

lemma fourier_PsiF_ae (F : ℝ → ℂ) (hF : ContinuousOn F (Set.Icc 0 1)) (f : L2 n) :
    ((𝓕 (PsiF n F hF f) : L2 n) : Rn n → ℂ) =ᵐ[volume] fun x => F (mr n x) * ((𝓕 f : L2 n) : Rn n → ℂ) x := by
  rw [PsiF, fourier_Psi]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (phiF F hF) (𝓕 f),
    (memF (n := n) F hF).coeFn_toLp] with x h1 h2
  have h3 : (phiF F hF : Rn n → ℂ) x = F (mr n x) := h2
  rw [h1, Pi.smul_apply', h3, smul_eq_mul]

lemma eq_of_fourier_ae {u v : L2 n}
    (h : ((𝓕 u : L2 n) : Rn n → ℂ) =ᵐ[volume] ((𝓕 v : L2 n) : Rn n → ℂ)) : u = v :=
  (Lp.fourierTransformₗᵢ (Rn n) ℂ).injective (Lp.ext h)

lemma PsiF_mul (F G : ℝ → ℂ) (hF : ContinuousOn F (Set.Icc 0 1))
    (hG : ContinuousOn G (Set.Icc 0 1)) (hFG : ContinuousOn (fun t => F t * G t) (Set.Icc 0 1))
    (f : L2 n) : PsiF n F hF (PsiF n G hG f) = PsiF n (fun t => F t * G t) hFG f := by
  apply eq_of_fourier_ae
  filter_upwards [fourier_PsiF_ae F hF (PsiF n G hG f), fourier_PsiF_ae G hG f,
    fourier_PsiF_ae _ hFG f] with x h1 h2 h3
  rw [h1, h2, h3]; ring

lemma PsiF_add (F G : ℝ → ℂ) (hF : ContinuousOn F (Set.Icc 0 1))
    (hG : ContinuousOn G (Set.Icc 0 1)) (hFG : ContinuousOn (fun t => F t + G t) (Set.Icc 0 1)) :
    PsiF n (fun t => F t + G t) hFG = PsiF n F hF + PsiF n G hG := by
  ext1 f
  apply eq_of_fourier_ae
  rw [add_apply, FourierAdd.fourier_add]
  filter_upwards [fourier_PsiF_ae F hF f, fourier_PsiF_ae G hG f,
    fourier_PsiF_ae _ hFG f, Lp.coeFn_add (𝓕 (PsiF n F hF f)) (𝓕 (PsiF n G hG f))]
    with x h1 h2 h3 h4
  rw [h3, h4, Pi.add_apply, h1, h2]; ring

lemma PsiF_sub (F G : ℝ → ℂ) (hF : ContinuousOn F (Set.Icc 0 1))
    (hG : ContinuousOn G (Set.Icc 0 1)) (hFG : ContinuousOn (fun t => F t - G t) (Set.Icc 0 1)) :
    PsiF n (fun t => F t - G t) hFG = PsiF n F hF - PsiF n G hG := by
  have := PsiF_add (n := n) (fun t => F t - G t) G hFG hG (by simpa using hF)
  simp only [sub_add_cancel] at this
  rw [this]; abel

lemma PsiF_const (c : ℂ) (hc : ContinuousOn (fun _ : ℝ => c) (Set.Icc 0 1)) :
    PsiF n (fun _ => c) hc = algebraMap ℂ (L2 n →L[ℂ] L2 n) c := by
  ext1 f
  apply eq_of_fourier_ae
  rw [Algebra.algebraMap_eq_smul_one, smul_apply,
    one_apply_eq_self, FourierSMul.fourier_smul]
  filter_upwards [fourier_PsiF_ae _ hc f, Lp.coeFn_smul c (𝓕 f)] with x h1 h2
  rw [h1, h2, Pi.smul_apply, smul_eq_mul]

lemma PsiF_congr (F G : ℝ → ℂ) (hF : ContinuousOn F (Set.Icc 0 1))
    (hG : ContinuousOn G (Set.Icc 0 1)) (h : ∀ t ∈ Set.Icc (0:ℝ) 1, F t = G t) :
    PsiF n F hF = PsiF n G hG := by
  ext1 f
  apply eq_of_fourier_ae
  filter_upwards [fourier_PsiF_ae F hF f, fourier_PsiF_ae G hG f] with x h1 h2
  rw [h1, h2, h _ ⟨(mr_pos x).le, mr_le_one x⟩]

lemma norm_PsiF_le (F : ℝ → ℂ) (hF : ContinuousOn F (Set.Icc 0 1)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖F t‖ ≤ c) : ‖PsiF n F hF‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun f => ?_
  rw [← Lp.norm_fourier_eq (PsiF n F hF f), ← Lp.norm_fourier_eq f]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [fourier_PsiF_ae F hF f] with x h1
  rw [h1, norm_mul]
  exact mul_le_mul_of_nonneg_right (h _ ⟨(mr_pos x).le, mr_le_one x⟩) (norm_nonneg _)


lemma cont_id : ContinuousOn (fun t : ℝ => (t : ℂ)) (Set.Icc 0 1) :=
  Complex.continuous_ofReal.continuousOn

noncomputable def R0 (n : ℕ) : L2 n →L[ℂ] L2 n := PsiF n (fun t => (t : ℂ)) cont_id

lemma contq (q : Polynomial ℂ) : ContinuousOn (fun t : ℝ => q.eval (t : ℂ)) (Set.Icc 0 1) :=
  (q.continuous.comp Complex.continuous_ofReal).continuousOn

lemma aeval_R0 (q : Polynomial ℂ) :
    Polynomial.aeval (R0 n) q = PsiF n (fun t => q.eval (t : ℂ)) (contq q) := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C]
    rw [PsiF_congr _ (fun _ => a) _ continuousOn_const (fun t _ => Polynomial.eval_C)]
    exact (PsiF_const a _).symm
  | add p q hp hq =>
    rw [map_add, hp, hq, ← PsiF_add _ _ _ _ ((contq p).add (contq q))]
    exact PsiF_congr _ _ _ _ (fun t _ => (Polynomial.eval_add).symm)
  | monomial k a ih =>
    have e : Polynomial.C a * Polynomial.X ^ (k + 1) =
        (Polynomial.C a * Polynomial.X ^ k) * Polynomial.X := by ring
    rw [e, map_mul, ih, Polynomial.aeval_X]
    ext1 f
    rw [mul_apply_eq_comp, R0, PsiF_mul _ _ _ _ ((contq _).mul cont_id)]
    exact congrArg (fun T : L2 n →L[ℂ] L2 n => T f)
      (PsiF_congr _ _ _ _ (fun t _ => by simp))

lemma R0_sa : IsSelfAdjoint (R0 n) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  simp only [ContinuousLinearMap.coe_coe]
  rw [← Lp.inner_fourier_eq (R0 n f), ← Lp.inner_fourier_eq f (R0 n g),
    MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  unfold R0
  filter_upwards [fourier_PsiF_ae _ cont_id f, fourier_PsiF_ae _ cont_id g] with x h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

lemma R0_norm : ‖R0 n‖ ≤ 1 := by
  refine norm_PsiF_le _ _ zero_le_one fun t ht => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact ht.2

lemma R0_spec {z : ℂ} (hz : z ∈ spectrum ℂ (R0 n)) :
    z = (z.re : ℂ) ∧ z.re ∈ Set.Icc (-1 : ℝ) 1 := by
  refine ⟨R0_sa.mem_spectrum_eq_re hz, ?_⟩
  have h1 := spectrum.norm_le_norm_mul_of_mem hz
  have h2 := Complex.abs_re_le_norm z
  have h4 : ‖(1 : L2 n →L[ℂ] L2 n)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  have h5 : ‖R0 n‖ * ‖(1 : L2 n →L[ℂ] L2 n)‖ ≤ 1 :=
    mul_le_one₀ R0_norm (norm_nonneg _) h4
  have h3 : |z.re| ≤ 1 := by linarith
  exact ⟨by linarith [neg_abs_le z.re], by linarith [le_abs_self z.re]⟩

lemma approx (G : ℝ → ℂ) (hG : Continuous G) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : Polynomial ℂ, ∀ t ∈ Set.Icc (-1:ℝ) 1, ‖q.eval (t : ℂ) - G t‖ ≤ ε := by
  obtain ⟨p1, h1⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun t => (G t).re)
    (Complex.continuous_re.comp hG).continuousOn (ε/2) (by positivity)
  obtain ⟨p2, h2⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun t => (G t).im)
    (Complex.continuous_im.comp hG).continuousOn (ε/2) (by positivity)
  refine ⟨p1.map Complex.ofRealHom + Polynomial.C Complex.I * p2.map Complex.ofRealHom,
    fun t ht => ?_⟩
  have e (p : Polynomial ℝ) : (p.map Complex.ofRealHom).eval (t : ℂ) = ((p.eval t : ℝ) : ℂ) := by
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply Complex.ofRealHom t
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, e, e]
  have k1 := h1 t ht
  have k2 := h2 t ht
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
  have k1' : |Polynomial.eval t p1 - (G t).re| < ε / 2 := k1
  have k2' : |Polynomial.eval t p2 - (G t).im| < ε / 2 := k2
  have r1 : Polynomial.eval t p1 + (0 * Polynomial.eval t p2 - 1 * 0) - (G t).re =
      Polynomial.eval t p1 - (G t).re := by ring
  have r2 : 0 + (0 * 0 + 1 * Polynomial.eval t p2) - (G t).im =
      Polynomial.eval t p2 - (G t).im := by ring
  rw [r1, r2]
  linarith

lemma cfc_R0 (G : ℝ → ℂ) (hG : Continuous G) :
    cfc (fun z : ℂ => G z.re) (R0 n) = PsiF n G hG.continuousOn := by
  have ha : IsStarNormal (R0 n) := (R0_sa (n := n)).isStarNormal
  have hc : ContinuousOn (fun z : ℂ => G z.re) (spectrum ℂ (R0 n)) :=
    (hG.comp Complex.continuous_re).continuousOn
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨q, hq⟩ := approx G hG (ε / 2) (by positivity)
  have hqc : ContinuousOn (fun z : ℂ => q.eval z) (spectrum ℂ (R0 n)) := q.continuous.continuousOn
  have h1 : cfc (fun z : ℂ => G z.re) (R0 n) - Polynomial.aeval (R0 n) q =
      cfc (fun z : ℂ => G z.re - q.eval z) (R0 n) := by
    rw [← cfc_polynomial q (R0 n) ha, cfc_sub _ _ (R0 n) hc hqc]
  have h2 : ‖cfc (fun z : ℂ => G z.re - q.eval z) (R0 n)‖ ≤ ε / 2 := by
    refine norm_cfc_le (by positivity) fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := R0_spec hz
    rw [hz1, Complex.ofReal_re, norm_sub_rev]
    exact hq _ hz2
  have h3 : Polynomial.aeval (R0 n) q - PsiF n G hG.continuousOn =
      PsiF n (fun t => q.eval (t : ℂ) - G t) ((contq q).sub hG.continuousOn) := by
    rw [aeval_R0, PsiF_sub]
  have h4 : ‖PsiF n (fun t => q.eval (t : ℂ) - G t) ((contq q).sub hG.continuousOn)‖ ≤ ε / 2 :=
    norm_PsiF_le _ _ (by positivity) fun t ht => hq t ⟨by linarith [ht.1], ht.2⟩
  rw [dist_eq_norm]
  calc _ ≤ ‖cfc (fun z : ℂ => G z.re) (R0 n) - Polynomial.aeval (R0 n) q‖ +
        ‖Polynomial.aeval (R0 n) q - PsiF n G hG.continuousOn‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 := by rw [h1, h3]; exact add_le_add h2 h4
    _ = ε := by ring

lemma rsmul_eq (r : ℝ) (S : 𝓢'(Rn n, ℂ)) : r • S = (r : ℂ) • S := by
  ext u
  simp [Complex.real_smul]

lemma key_L (T : 𝓢'(Rn n, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : Rn n => (mr n x : ℂ)) (𝓕 (T - Δ T)) = 𝓕 T := by
  have hg : (fun x : Rn n => ((‖x‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have e1 : 𝓕 (T - Δ T) = 𝓕 T + (((2 * Real.pi) ^ 2 : ℝ) : ℂ) •
      TemperedDistribution.smulLeftCLM ℂ (fun x : Rn n => ((‖x‖ ^ 2 : ℝ) : ℂ)) (𝓕 T) := by
    rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM,
      TemperedDistribution.fourierMultiplierCLM_apply,
      ← fourierCLM_apply (R := ℂ) (f := T - _), map_sub, ContinuousLinearMap.map_smul_of_tower,
      fourierCLM_apply, fourierCLM_apply, fourier_fourierInv_eq, rsmul_eq,
      Complex.ofReal_neg]
    ext u
    simp
  have hcm : ((((2 * Real.pi) ^ 2 : ℝ) : ℂ) • ((fun x : Rn n => ((‖x‖ ^ 2 : ℝ) : ℂ)) *
      fun x => (mr n x : ℂ))).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).smul (hg.mul mr_tg)
  rw [e1, map_add, map_smul, TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hg mr_tg,
    ← smul_apply, ← TemperedDistribution.smulLeftCLM_smul (hg.mul mr_tg),
    ← add_apply, ← TemperedDistribution.smulLeftCLM_add mr_tg hcm]
  have e3 : ((fun x : Rn n => (mr n x : ℂ)) + (((2 * Real.pi) ^ 2 : ℝ) : ℂ) •
      ((fun x : Rn n => ((‖x‖ ^ 2 : ℝ) : ℂ)) * fun x => (mr n x : ℂ))) = fun _ => (1 : ℂ) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    have h5 := mr_hC x
    rw [hC] at h5
    rw [← h5]; push_cast; ring
  rw [e3, TemperedDistribution.smulLeftCLM_const, one_smul]

lemma smul_m_inj {S S' : 𝓢'(Rn n, ℂ)}
    (h : TemperedDistribution.smulLeftCLM ℂ (fun x : Rn n => (mr n x : ℂ)) S =
      TemperedDistribution.smulLeftCLM ℂ (fun x : Rn n => (mr n x : ℂ)) S') : S = S' := by
  have h1 := congrArg (TemperedDistribution.smulLeftCLM ℂ (fun x : Rn n => hC n x)) h
  rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply mr_tg hC_tg,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply mr_tg hC_tg] at h1
  have e : ((fun x : Rn n => (mr n x : ℂ)) * fun x => hC n x) = fun _ => (1 : ℂ) :=
    funext fun x => mr_hC x
  rw [e, TemperedDistribution.smulLeftCLM_const, TemperedDistribution.smulLeftCLM_const,
    one_smul, one_smul] at h1
  exact h1

lemma toTD_R0 (ψ : L2 n) :
    (𝓕 (Lp.toTemperedDistribution (R0 n ψ)) : 𝓢'(Rn n, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ (fun x : Rn n => (mr n x : ℂ))
        (Lp.toTemperedDistribution (𝓕 ψ : L2 n)) := by
  rw [Lp.fourier_toTemperedDistribution_eq, R0, PsiF, fourier_Psi]
  exact Lp.toTemperedDistribution_smul_eq mr_tg (memF _ cont_id) (𝓕 ψ)

lemma toTD_inj {a b : L2 n}
    (h : Lp.toTemperedDistribution a = Lp.toTemperedDistribution b) : a = b := by
  have hk := Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure (Rn n))) (p := 2)
  have hm : a - b ∈ (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Rn n)) 2).ker := by
    simp only [LinearMap.mem_ker, map_sub, ContinuousLinearMap.coe_coe,
      Lp.toTemperedDistributionCLM_apply, h, sub_self]
  rw [hk] at hm
  exact sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 hm)

lemma fourierTD_inj {S S' : 𝓢'(Rn n, ℂ)} (h : 𝓕 S = 𝓕 S') : S = S' := by
  have h1 := congrArg 𝓕⁻ h
  rwa [fourierInv_fourier_eq, fourierInv_fourier_eq] at h1

lemma R0_res : IsResolvent n (R0 n) := by
  intro ψ
  apply fourierTD_inj
  apply smul_m_inj
  rw [key_L, toTD_R0, Lp.fourier_toTemperedDistribution_eq]

lemma res_unique (R : L2 n →L[ℂ] L2 n) (hR : IsResolvent n R) : R = R0 n := by
  ext1 ψ
  have h2 : 𝓕 (Lp.toTemperedDistribution (R ψ)) = 𝓕 (Lp.toTemperedDistribution (R0 n ψ)) := by
    rw [← key_L, hR ψ, toTD_R0, Lp.fourier_toTemperedDistribution_eq]
  rw [Lp.fourier_toTemperedDistribution_eq, Lp.fourier_toTemperedDistribution_eq] at h2
  exact (Lp.fourierTransformₗᵢ (Rn n) ℂ).injective (toTD_inj h2)


lemma cutoff_eq_one {N : ℕ} {x : ℝ} (h : x ≤ N) : cutoff N x = 1 := by
  unfold cutoff
  apply min_eq_left
  exact le_max_of_le_right (by linarith)

lemma cutoff_mem (N : ℕ) (x : ℝ) : 0 ≤ cutoff N x ∧ cutoff N x ≤ 1 := by
  unfold cutoff
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma ev_cutoff (x : ℝ) : ∀ᶠ N : ℕ in atTop, cutoff N x = 1 :=
  eventually_atTop.2 ⟨⌈x⌉₊, fun N hN =>
    cutoff_eq_one ((Nat.le_ceil x).trans (by exact_mod_cast hN))⟩

lemma cutoff_cont (N : ℕ) : Continuous (cutoff N) := by
  unfold cutoff
  exact continuous_const.min (continuous_const.max (continuous_const.sub continuous_id))

lemma rs_cont {g : ℝ → ℂ} (hg : Continuous g) (N : ℕ) : Continuous (resolventSymbol g N) := by
  set c : ℝ := 1 / ((N : ℝ) + 2) with hc
  have hc0 : 0 < c := by positivity
  have e : resolventSymbol g N =
      fun t => g (1 / max t c - 1) * (cutoff N (1 / max t c - 1) : ℂ) := by
    funext t
    unfold resolventSymbol
    rcases le_or_gt c t with h | h
    · rw [max_eq_left h, if_pos (hc0.trans_le h)]
    · rw [max_eq_right h.le]
      have h1 : 1 / c - 1 = (N : ℝ) + 1 := by rw [hc, one_div_one_div]; ring
      have h2 : cutoff N ((N : ℝ) + 1) = 0 := by unfold cutoff; simp
      rw [h1, h2]
      split_ifs with ht
      · have h3 : 1 / c < 1 / t := one_div_lt_one_div_of_lt ht h
        have h4 : cutoff N (1 / t - 1) = 0 := by
          unfold cutoff
          rw [max_eq_left (by linarith), min_eq_right zero_le_one]
        rw [h4]; simp
      · simp
  rw [e]
  have hm : Continuous fun t : ℝ => 1 / max t c - 1 :=
    (continuous_const.div (continuous_id.max continuous_const)
      fun t => (hc0.trans_le (le_max_right t c)).ne').sub continuous_const
  exact (hg.comp hm).mul (Complex.continuous_ofReal.comp ((cutoff_cont N).comp hm))

lemma rs_mr (g : ℝ → ℂ) (N : ℕ) (x : Rn n) :
    resolventSymbol g N (mr n x) =
      g (4 * Real.pi ^ 2 * ‖x‖ ^ 2) * (cutoff N (4 * Real.pi ^ 2 * ‖x‖ ^ 2) : ℂ) := by
  unfold resolventSymbol
  rw [if_pos (mr_pos x), mr_inv]

lemma graph_iff (g : ℝ → ℂ) (hg : Continuous g) (ψ u : L2 n) :
    Tendsto (fun N : ℕ => PsiF n (resolventSymbol g N) (rs_cont hg N).continuousOn ψ) atTop
      (𝓝 u) ↔
    ((𝓕 u : L2 n) : Rn n → ℂ) =ᵐ[volume]
      fun ξ => g (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ((𝓕 ψ : L2 n) : Rn n → ℂ) ξ := by
  set v : ℕ → L2 n := fun N => 𝓕 (PsiF n (resolventSymbol g N) (rs_cont hg N).continuousOn ψ)
    with hv
  have hvae : ∀ N, ((v N : L2 n) : Rn n → ℂ) =ᵐ[volume] fun ξ => g (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) *
      (cutoff N (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℂ) * ((𝓕 ψ : L2 n) : Rn n → ℂ) ξ := by
    intro N
    filter_upwards [fourier_PsiF_ae _ (rs_cont hg N).continuousOn ψ] with x h1
    rw [hv]; simp only; rw [h1, rs_mr]
  have e1 : Tendsto (fun N : ℕ => PsiF n (resolventSymbol g N) (rs_cont hg N).continuousOn ψ)
      atTop (𝓝 u) ↔ Tendsto v atTop (𝓝 (𝓕 u : L2 n)) :=
    (Lp.fourierTransformₗᵢ (Rn n) ℂ).toHomeomorph.isInducing.tendsto_nhds_iff
  rw [e1]
  constructor
  · intro hT
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hT).exists_seq_tendsto_ae
    filter_upwards [hae, ae_all_iff.2 hvae] with x h1 h2
    refine tendsto_nhds_unique h1 ?_
    simp only [h2]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hns.tendsto_atTop.eventually (ev_cutoff (4 * Real.pi ^ 2 * ‖x‖ ^ 2))]
      with i hi
    rw [hi]; simp
  · intro hw
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    set w : Rn n → ℂ := ((𝓕 u : L2 n) : Rn n → ℂ) with hwdef
    have hcongr : ∀ N, eLpNorm (⇑(v N) - w) 2 volume =
        eLpNorm (fun x => ((cutoff N (4 * Real.pi ^ 2 * ‖x‖ ^ 2) : ℂ) - 1) * w x) 2 volume := by
      intro N
      apply eLpNorm_congr_ae
      filter_upwards [hvae N, hw] with x h1 h2
      rw [Pi.sub_apply, h1, h2]; ring
    simp_rw [hcongr]
    have hmeas : ∀ N : ℕ, AEStronglyMeasurable
        (fun x => ((cutoff N (4 * Real.pi ^ 2 * ‖x‖ ^ 2) : ℂ) - 1) * w x) volume := fun N =>
      (((Complex.continuous_ofReal.comp ((cutoff_cont N).comp
        (continuous_const.mul (continuous_norm.pow 2)))).sub
          continuous_const).aestronglyMeasurable).mul (Lp.aestronglyMeasurable _)
    have hfin : ∫⁻ x, ‖w x‖ₑ ^ (2:ℝ) ∂volume ≠ ⊤ := by
      have h := Lp.eLpNorm_lt_top (𝓕 u : L2 n)
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top] at h
      simpa using h.ne
    have hlim : Tendsto (fun N : ℕ => ∫⁻ x, ‖((cutoff N (4 * Real.pi ^ 2 * ‖x‖ ^ 2) : ℂ) - 1) *
        w x‖ₑ ^ (2:ℝ) ∂volume) atTop (𝓝 0) := by
      have h := tendsto_lintegral_of_dominated_convergence' (f := fun _ => 0)
        (F := fun N x => ‖((cutoff N (4 * Real.pi ^ 2 * ‖x‖ ^ 2) : ℂ) - 1) * w x‖ₑ ^ (2:ℝ))
        (fun x => ‖w x‖ₑ ^ (2:ℝ)) (fun N => (hmeas N).enorm.pow_const (2:ℝ))
        (fun N => Eventually.of_forall fun x => by
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [enorm_mul]
          have hc := cutoff_mem N (4 * Real.pi ^ 2 * ‖x‖ ^ 2)
          have h1 : ‖((cutoff N (4 * Real.pi ^ 2 * ‖x‖ ^ 2) : ℂ) - 1)‖ₑ ≤ 1 := by
            rw [← ofReal_norm]
            refine ENNReal.ofReal_le_one.2 ?_
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
              abs_le]
            constructor <;> linarith
          calc _ ≤ 1 * ‖w x‖ₑ := by gcongr
            _ = ‖w x‖ₑ := one_mul _) hfin
        (Eventually.of_forall fun x => tendsto_const_nhds.congr' (by
          filter_upwards [ev_cutoff (4 * Real.pi ^ 2 * ‖x‖ ^ 2)] with N hN
          rw [hN]; simp))
      simpa using h
    simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
    have h := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp hlim
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h

theorem aux : type_of% @OMA.S_mo_364941.main := by
  intro n
  refine ⟨⟨R0 n, R0_res⟩, fun R hR g hg => ?_⟩
  rw [res_unique R hR]
  ext ⟨ψ, u⟩
  simp only [funcCalcGraph, fourierMultiplierGraph, Set.mem_ofPred_eq]
  have e : (fun N : ℕ => cfc (fun z : ℂ => resolventSymbol g N z.re) (R0 n) ψ) =
      fun N => PsiF n (resolventSymbol g N) (rs_cont hg N).continuousOn ψ :=
    funext fun N => by rw [cfc_R0 _ (rs_cont hg N)]
  rw [e]
  exact graph_iff g hg ψ u
end OMA.W3019
theorem OMA.solution : type_of% @OMA.S_mo_364941.main := OMA.W3019.aux
