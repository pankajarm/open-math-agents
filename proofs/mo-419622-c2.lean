import OMAStatements.S_mo_419622_c2
import Mathlib


open Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal Convolution

namespace OMA.S_mo_419622_c2.Sol

variable {d : ℕ}

/-- a.e. bound from an `L^∞` bound. -/
lemma ae_norm_le {F : Type} [NormedAddCommGroup F] {u : E d → F} {C : ℝ≥0}
    (h : eLpNorm u ∞ volume ≤ C) : ∀ᵐ x, ‖u x‖ ≤ C := by
  filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := volume)] with x hx
  have h2 : ‖u x‖ₑ ≤ (C : ℝ≥0∞) := hx.trans (by simpa using h)
  have h3 : (‖u x‖₊ : ℝ≥0∞) ≤ C := by simpa [enorm_eq_nnnorm] using h2
  have h4 : ‖u x‖₊ ≤ C := by exact_mod_cast h3
  exact_mod_cast h4

/-- Hölder `L^∞`-`L^1` bound for the pairing. -/
lemma norm_integral_inner_le {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u g : E d → F} {C : ℝ} (hu : ∀ᵐ x, ‖u x‖ ≤ C) (hg : Integrable g) :
    ‖∫ x, inner ℝ (u x) (g x)‖ ≤ C * ∫ x, ‖g x‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.norm.const_mul C) ?_
  filter_upwards [hu] with x hx
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- (B): the distributional derivative of the weak limit is bounded on `L^1`. -/
lemma limit_bound {Φ : ℝ → E d → ℝ} {DΦ : ℝ → E d → E d} {Φ₀ : E d → ℝ} {C : ℝ≥0}
    (hgrad : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, IsWeakGradient (Φ ε) (DΦ ε))
    (hD : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, MemLp (DΦ ε) ∞ volume ∧ eLpNorm (DΦ ε) ∞ volume ≤ C)
    (hlim : TendstoWeakly Φ Φ₀) (φ : E d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (v : E d) :
    ‖∫ x, Φ₀ x * fderiv ℝ φ x v‖ ≤ C * ‖v‖ * ∫ x, ‖φ x‖ := by
  have hint : Integrable (fun x => fderiv ℝ φ x v) :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have h1 := hlim (fun x => fderiv ℝ φ x v) hint
  have e : ∀ u : E d → ℝ,
      (∫ x, inner ℝ (u x) (fderiv ℝ φ x v)) = ∫ x, u x * fderiv ℝ φ x v := by
    intro u
    congr 1
    ext x
    simp [mul_comm]
  simp only [e] at h1
  refine le_of_tendsto h1.norm ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  rw [hgrad ε hε φ hφ hc v, norm_neg]
  have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  have e1 : (fun x => inner ℝ (DΦ ε x) v * φ x) = fun x => inner ℝ (DΦ ε x) (φ x • v) := by
    ext x
    rw [inner_smul_right, mul_comm]
  rw [e1]
  refine (norm_integral_inner_le (ae_norm_le (hD ε hε).2) (hφi.smul_const v)).trans ?_
  have e2 : (fun x => ‖φ x • v‖) = fun x => ‖v‖ * ‖φ x‖ := by
    ext x
    rw [norm_smul, mul_comm]
  rw [e2, integral_const_mul]
  exact le_of_eq (by ring)

lemma integrable_inner {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u g : E d → F} (hu : MemLp u ∞ volume) (hg : Integrable g) :
    Integrable (fun x => inner ℝ (u x) (g x)) := by
  have hb := ae_norm_le (u := u) (C := (eLpNorm u ∞ volume).toNNReal)
    (ENNReal.coe_toNNReal hu.eLpNorm_ne_top).ge
  refine Integrable.mono' (hg.norm.const_mul ((eLpNorm u ∞ volume).toNNReal : ℝ))
    (hu.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

lemma inner_expand (a b : E d) :
    inner ℝ a b = ∑ i, inner ℝ a (EuclideanSpace.single i (1:ℝ)) * b i := by
  simp [EuclideanSpace.inner_single_right, PiLp.inner_apply, mul_comm]

lemma exists_grad_of_lipschitz {Φ₀ : E d → ℝ} {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hfe : f =ᵐ[volume] Φ₀) :
    ∃ DΦ₀ : E d → E d, MemLp DΦ₀ ∞ volume ∧ IsWeakGradient Φ₀ DΦ₀ := by
  let e : Fin (2 * d) → E d := fun i => EuclideanSpace.single i (1:ℝ)
  refine ⟨fun x => ∑ i, lineDeriv ℝ f x (e i) • e i, ?_, ?_⟩
  · refine memLp_top_of_bound ?_ (∑ _i : Fin (2 * d), (C : ℝ)) (.of_forall fun x => ?_)
    · refine (Finset.measurable_sum _ fun i _ => ?_).aestronglyMeasurable
      exact (measurable_lineDeriv hf.continuous).smul_const _
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have := norm_lineDeriv_le_of_lipschitz ℝ hf (x₀ := x) (v := e i)
      rw [norm_smul]
      simpa [e] using this
  · intro φ hφ hc v
    obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hφ (by simp)
    have h1 := hf.integral_lineDeriv_mul_eq (μ := volume) hD hc v
    have hv : ∑ i, v i • e i = v := by
      simpa [e] using (EuclideanSpace.basisFun (Fin (2 * d)) ℝ).sum_repr v
    have h2 : ∀ᵐ x, inner ℝ (∑ i, lineDeriv ℝ f x (e i) • e i) v = lineDeriv ℝ f x v := by
      filter_upwards [hf.ae_lineDeriv_sum_eq (μ := volume) Finset.univ (fun i => v i) e] with x hx
      rw [hv] at hx
      rw [hx]
      simp [sum_inner, inner_smul_left, EuclideanSpace.inner_single_left, e, mul_comm]
    calc ∫ x, Φ₀ x * fderiv ℝ φ x v = ∫ x, f x * fderiv ℝ φ x v :=
          integral_congr_ae (by filter_upwards [hfe] with x hx; rw [hx])
      _ = - ∫ x, lineDeriv ℝ φ x (-v) * f x := by
          rw [← integral_neg]
          congr 1
          ext x
          rw [((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv]
          simp [mul_comm]
      _ = - ∫ x, lineDeriv ℝ f x v * φ x := by rw [h1]
      _ = - ∫ x, inner ℝ (∑ i, lineDeriv ℝ f x (e i) • e i) v * φ x := by
          congr 1
          exact integral_congr_ae (by filter_upwards [h2] with x hx; rw [hx])

lemma exists_lipschitz_rep {Φ₀ : E d → ℝ} {C : ℝ≥0} (hΦ₀ : MemLp Φ₀ ∞ volume)
    (hB : ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : E d,
      ‖∫ x, Φ₀ x * fderiv ℝ φ x v‖ ≤ C * ‖v‖ * ∫ x, ‖φ x‖) :
    ∃ f : E d → ℝ, LipschitzWith C f ∧ f =ᵐ[volume] Φ₀ := by
  have hloc : LocallyIntegrable Φ₀ volume := hΦ₀.locallyIntegrable le_top
  let ρ : ℕ → ContDiffBump (0 : E d) := fun n =>
    ⟨1 / ((n + 2 : ℕ) : ℝ), 2 / ((n + 2 : ℕ) : ℝ), by positivity, by gcongr; norm_num⟩
  let u : ℕ → E d → ℝ := fun n =>
    ((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ₀)
  have hconv : ∀ᵐ x, Tendsto (fun n => u n x) atTop (𝓝 (Φ₀ x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
      ((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).comp (tendsto_add_atTop_nat 2))
      (.of_forall fun n => le_of_eq (by simp [ρ]; ring)) hloc
  have hlip : ∀ n, LipschitzWith C (u n) := by
    intro n
    set r : E d → ℝ := (ρ n).normed volume with hr
    have hrc : HasCompactSupport r := (ρ n).hasCompactSupport_normed
    have hrs : ContDiff ℝ ∞ r := (ρ n).contDiff_normed
    have hu : u n = (Φ₀ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] r) :=
      (convolution_flip _).symm
    have hd : ∀ x, HasFDerivAt (u n)
        ((Φ₀ ⋆[((ContinuousLinearMap.lsmul ℝ ℝ).flip).precompR (E d), volume] fderiv ℝ r) x) x := by
      intro x
      rw [hu]
      exact hrc.hasFDerivAt_convolution_right _ hloc (hrs.of_le (by simp)) x
    refine lipschitzWith_of_nnnorm_fderiv_le (fun x => (hd x).differentiableAt) fun x => ?_
    rw [(hd x).fderiv]
    have hop : ‖(Φ₀ ⋆[((ContinuousLinearMap.lsmul ℝ ℝ).flip).precompR (E d), volume]
        fderiv ℝ r) x‖ ≤ (C : ℝ) := by
      refine ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg fun v => ?_
      rw [convolution_precompR_apply _ hloc (hrc.fderiv ℝ) (hrs.continuous_fderiv (by simp)) x v]
      have hφs : ContDiff ℝ ∞ (fun t => r (x - t)) := hrs.comp (contDiff_const.sub contDiff_id)
      have hφc : HasCompactSupport (fun t => r (x - t)) :=
        hrc.comp_isClosedEmbedding (Homeomorph.subLeft x).isClosedEmbedding
      have h1 := hB _ hφs hφc v
      have hfd : ∀ t, fderiv ℝ (fun t => r (x - t)) t v = - fderiv ℝ r (x - t) v := by
        intro t
        have h2 : fderiv ℝ (fun t => r (x - t)) t
            = (fderiv ℝ r (x - t)).comp (0 - ContinuousLinearMap.id ℝ (E d)) :=
          ((hrs.differentiable (by simp) (x - t)).hasFDerivAt.comp t
            ((hasFDerivAt_const x t).sub (hasFDerivAt_id t))).fderiv
        rw [h2]
        simp
      have hint1 : ∫ t, ‖r (x - t)‖ = 1 := by
        have h3 : ∀ t, ‖r (x - t)‖ = r (x - t) := fun t =>
          Real.norm_of_nonneg ((ρ n).nonneg_normed _)
        simp only [h3]
        rw [integral_sub_left_eq_self r volume x]
        exact (ρ n).integral_normed
      rw [hint1, mul_one] at h1
      simp only [hfd] at h1
      have h4 : (Φ₀ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] fun a => fderiv ℝ r a v) x
          = - ∫ t, Φ₀ t * -(fderiv ℝ r (x - t) v) := by
        rw [convolution_def, ← integral_neg]
        congr 1
        ext t
        simp [mul_comm]
      rw [h4, norm_neg]
      exact h1
    exact_mod_cast hop
  obtain ⟨g, hg, hgS⟩ := LipschitzOnWith.extend_real (f := Φ₀)
    (s := {x | Tendsto (fun n => u n x) atTop (𝓝 (Φ₀ x))}) (K := C)
    (LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
      le_of_tendsto (Filter.Tendsto.dist hx hy) (.of_forall fun n => (hlip n).dist_le_mul x y))
  exact ⟨g, hg, by filter_upwards [hconv] with x hx; exact (hgS hx).symm⟩

lemma part2 {Φ : ℝ → E d → ℝ} {DΦ : ℝ → E d → E d} {Φ₀ : E d → ℝ} {C : ℝ≥0}
    (hgrad : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, IsWeakGradient (Φ ε) (DΦ ε))
    (hD : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, MemLp (DΦ ε) ∞ volume ∧ eLpNorm (DΦ ε) ∞ volume ≤ C)
    (hlim : TendstoWeakly Φ Φ₀) (G : E d → E d) (hG : MemLp G ∞ volume)
    (hG' : IsWeakGradient Φ₀ G) : TendstoWeakly DΦ G := by
  let e : Fin (2 * d) → E d := fun i => EuclideanSpace.single i (1:ℝ)
  have smooth : ∀ g' : E d → E d, ContDiff ℝ ∞ g' → HasCompactSupport g' →
      Tendsto (fun ε => ∫ x, inner ℝ (DΦ ε x) (g' x)) (𝓝[>] 0)
        (𝓝 (∫ x, inner ℝ (G x) (g' x))) := by
    intro g' hs' hc'
    have hsi : ∀ i, ContDiff ℝ ∞ (fun y => g' y i) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hs'
    have hci : ∀ i, HasCompactSupport (fun y => g' y i) := fun i =>
      hc'.comp_left (g := fun y : E d => y i) rfl
    have key : ∀ (u : E d → ℝ) (U : E d → E d), MemLp U ∞ volume → IsWeakGradient u U →
        ∫ x, inner ℝ (U x) (g' x) = - ∑ i, ∫ x, u x * fderiv ℝ (fun y => g' y i) x (e i) := by
      intro u U hU hUw
      have h0 : ∀ x, inner ℝ (U x) (g' x) = ∑ i, inner ℝ (U x) (e i) * g' x i :=
        fun x => inner_expand _ _
      simp only [h0]
      rw [integral_finsetSum _ (fun i _ => ?_)]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hUw (fun y => g' y i) (hsi i) (hci i) (e i)]
        simp
      · have h5 := integrable_inner hU
          (((hsi i).continuous.integrable_of_hasCompactSupport (hci i)).smul_const (e i))
        refine h5.congr (.of_forall fun x => ?_)
        simp [inner_smul_right, mul_comm]
    rw [key Φ₀ G hG hG']
    have h6 : Tendsto (fun ε => - ∑ i, ∫ x, Φ ε x * fderiv ℝ (fun y => g' y i) x (e i)) (𝓝[>] 0)
        (𝓝 (- ∑ i, ∫ x, Φ₀ x * fderiv ℝ (fun y => g' y i) x (e i))) := by
      refine (tendsto_finsetSum _ fun i _ => ?_).neg
      have h := hlim (fun x => fderiv ℝ (fun y => g' y i) x (e i))
        ((((hsi i).continuous_fderiv (by simp)).clm_apply
          continuous_const).integrable_of_hasCompactSupport ((hci i).fderiv_apply ℝ (e i)))
      simpa [mul_comm] using h
    refine h6.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    exact (key (Φ ε) (DΦ ε) (hD ε hε).1 (hgrad ε hε)).symm
  intro g hg
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ≥0, eLpNorm G ∞ volume ≤ C₀ :=
    ⟨(eLpNorm G ∞ volume).toNNReal, (ENNReal.coe_toNNReal hG.eLpNorm_ne_top).ge⟩
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set η : ℝ := δ / (2 * (C + C₀ + 1)) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨g', hc', hs', hle⟩ := MeasureTheory.MemLp.exist_eLpNorm_sub_le (μ := volume) (p := 1)
    (by simp) le_rfl (memLp_one_iff_integrable.2 hg) hηpos
  have hg'i : Integrable g' := hs'.continuous.integrable_of_hasCompactSupport hc'
  have hsub : Integrable (g - g') := hg.sub hg'i
  have hdiff : ∫ x, ‖(g - g') x‖ ≤ η := by
    rw [eLpNorm_one_eq_lintegral_enorm] at hle
    rw [integral_norm_eq_lintegral_enorm hsub.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hηpos.le hle
  filter_upwards [(smooth g' hs' hc').eventually (Metric.ball_mem_nhds _ (half_pos hδ)),
    Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε h1 hε
  have a1 : ‖∫ x, inner ℝ (DΦ ε x) ((g - g') x)‖ ≤ C * η :=
    (norm_integral_inner_le (ae_norm_le (hD ε hε).2) hsub).trans (by gcongr)
  have a2 : ‖∫ x, inner ℝ (G x) ((g - g') x)‖ ≤ C₀ * η :=
    (norm_integral_inner_le (ae_norm_le hC₀) hsub).trans (by gcongr)
  have split : ∀ U : E d → E d, MemLp U ∞ volume → ∫ x, inner ℝ (U x) (g x)
      = (∫ x, inner ℝ (U x) ((g - g') x)) + ∫ x, inner ℝ (U x) (g' x) := by
    intro U hU
    refine Eq.trans ?_ (integral_add (integrable_inner hU hsub) (integrable_inner hU hg'i))
    congr 1
    ext x
    simp [inner_sub_right]
  rw [split (DΦ ε) (hD ε hε).1, split G hG, Real.dist_eq]
  rw [Real.dist_eq] at h1
  have e3 : (C + C₀) * η < δ / 2 := by
    rw [hη]
    have hpos : (0:ℝ) < 2 * (C + C₀ + 1) := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hpos]
    have h7 : (0:ℝ) ≤ C + C₀ := by positivity
    nlinarith
  have e4 : (C:ℝ) * η + C₀ * η < δ / 2 := by linarith [add_mul (C:ℝ) C₀ η]
  have a1' := abs_le.1 (show |∫ x, inner ℝ (DΦ ε x) ((g - g') x)| ≤ C * η from a1)
  have a2' := abs_le.1 (show |∫ x, inner ℝ (G x) ((g - g') x)| ≤ C₀ * η from a2)
  have h1' := abs_lt.1 h1
  rw [abs_lt]
  constructor <;> linarith [a1'.1, a1'.2, a2'.1, a2'.2, h1'.1, h1'.2]

end OMA.S_mo_419622_c2.Sol

theorem OMA.solution : type_of% @OMA.S_mo_419622_c2.main := by
  intro d Φ DΦ Φ₀ hgrad hΦ hDΦ hΦ₀ hlim
  obtain ⟨C, hC⟩ := hDΦ
  refine ⟨?_, fun G hG hG' => OMA.S_mo_419622_c2.Sol.part2 hgrad hC hlim G hG hG'⟩
  obtain ⟨f, hf, hfe⟩ := OMA.S_mo_419622_c2.Sol.exists_lipschitz_rep hΦ₀
    (OMA.S_mo_419622_c2.Sol.limit_bound hgrad hC hlim)
  exact OMA.S_mo_419622_c2.Sol.exists_grad_of_lipschitz hf hfe
