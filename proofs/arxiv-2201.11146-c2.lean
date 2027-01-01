import OMAStatements.S_arxiv_2201_11146_c2
import Mathlib

namespace P220111146
open OMA.S_arxiv_2201_11146_c2 MeasureTheory ProbabilityTheory Filter Topology

/-- two-sided Laplace transform -/
noncomputable def E (d : ℝ → ℝ) (z : ℂ) : ℂ := ∫ ξ, (d ξ : ℂ) * Complex.exp (z * ξ)

lemma int_exp {δ : ℝ} {d : ℝ → ℝ} (hd : Integrable d) (hs : ∀ ξ, ξ ∉ Set.Icc (-δ) δ → d ξ = 0)
    (z : ℂ) : Integrable (fun ξ : ℝ => (d ξ : ℂ) * Complex.exp (z * ξ)) := by
  have h1 : IntegrableOn (fun ξ : ℝ => (d ξ : ℂ) * Complex.exp (z * ξ)) (Set.Icc (-δ) δ) :=
    hd.ofReal.integrableOn.mul_continuousOn (by fun_prop) isCompact_Icc
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
  intro ξ hξ
  by_contra h
  exact hξ (by simp [hs ξ h])

lemma int_pos {d : ℝ → ℝ} (hd : Integrable d) {g : ℝ → ℂ} (hg : Continuous g)
    (h : Integrable fun ξ => (d ξ : ℂ) * g ξ) :
    Integrable fun ξ => ((ENNReal.ofReal (d ξ)).toReal) • g ξ := by
  refine h.mono ?_ (ae_of_all _ fun ξ => ?_)
  · exact hd.1.aemeasurable.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable.smul
      hg.aestronglyMeasurable
  · rw [norm_smul, norm_mul, ENNReal.toReal_ofReal']
    gcongr
    rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)

noncomputable def M (d : ℝ → ℝ) : Measure ℝ := volume.withDensity fun ξ => ENNReal.ofReal (d ξ)

lemma M_exp {δ : ℝ} {d : ℝ → ℝ} (hd : Integrable d) (hs : ∀ ξ, ξ ∉ Set.Icc (-δ) δ → d ξ = 0) :
    integrableExpSet id (M d) = Set.univ := by
  refine Set.eq_univ_of_forall fun t => ?_
  change Integrable (fun ξ : ℝ => Real.exp (t * ξ)) (M d)
  rw [M, integrable_withDensity_iff_integrable_smul₀' hd.1.aemeasurable.ennreal_ofReal (by simp)]
  have h := (int_pos hd (g := fun ξ : ℝ => Complex.exp (t * ξ)) (by fun_prop) (int_exp hd hs t)).re
  refine h.congr (ae_of_all _ fun ξ => ?_)
  have : Complex.exp (t * ξ) = ((Real.exp (t * ξ) : ℝ) : ℂ) := by push_cast; rfl
  simp only [this]
  simp [← Complex.ofReal_mul, -Complex.ofReal_exp]

lemma E_eq {δ : ℝ} {d : ℝ → ℝ} (hd : Integrable d) (hs : ∀ ξ, ξ ∉ Set.Icc (-δ) δ → d ξ = 0)
    (z : ℂ) : E d z = complexMGF id (M d) z - complexMGF id (M fun ξ => - d ξ) z := by
  have h1 := int_pos hd (g := fun ξ : ℝ => Complex.exp (z * ξ)) (by fun_prop) (int_exp hd hs z)
  have hn : Integrable fun ξ => - d ξ := hd.neg
  have h2 := int_pos hn (g := fun ξ : ℝ => Complex.exp (z * ξ)) (by fun_prop)
    (int_exp (δ := δ) hn (fun ξ h => by simp [hs ξ h]) z)
  simp only [complexMGF, M, id]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hd.1.aemeasurable.ennreal_ofReal (by simp),
    integral_withDensity_eq_integral_toReal_smul₀ hn.1.aemeasurable.ennreal_ofReal (by simp)]
  refine Eq.trans ?_ (integral_sub h1 h2)
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  beta_reduce
  rw [← sub_smul, Complex.real_smul]
  congr 2
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  rcases le_total (d ξ) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- a compactly supported integrable function whose Fourier transform is constant near `0` is zero -/
lemma zero_of_const {δ : ℝ} {d : ℝ → ℝ} (hd : Integrable d)
    (hs : ∀ ξ, ξ ∉ Set.Icc (-δ) δ → d ξ = 0)
    (h : ∀ᶠ u : ℝ in 𝓝 0, E d (u * Complex.I) = E d 0) : d =ᵐ[volume] 0 := by
  have hn : Integrable fun ξ => - d ξ := hd.neg
  have hs' : ∀ ξ, ξ ∉ Set.Icc (-δ) δ → (fun ξ => - d ξ) ξ = 0 := fun ξ h => by simp [hs ξ h]
  have an : AnalyticOnNhd ℂ (E d) Set.univ := by
    have a1 := analyticOnNhd_complexMGF (X := id) (μ := M d)
    have a2 := analyticOnNhd_complexMGF (X := id) (μ := M fun ξ => - d ξ)
    rw [M_exp hd hs] at a1
    rw [M_exp hn hs'] at a2
    simp only [interior_univ, Set.mem_univ, Set.ofPred_true] at a1 a2
    rw [show E d = _ from funext (E_eq hd hs)]
    exact a1.sub a2
  have cst : E d = fun _ => E d 0 := by
    refine an.eq_of_frequently_eq (z₀ := 0) analyticOnNhd_const ?_
    have tt : Tendsto (fun u : ℝ => (u : ℂ) * Complex.I) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun u : ℝ => (u : ℂ) * Complex.I := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        simpa using hu
    exact tt.frequently (h.filter_mono nhdsWithin_le_nhds).frequently
  have K : E d 0 = 0 := by
    have rl := Real.tendsto_integral_exp_smul_cocompact (fun ξ => (d ξ : ℂ))
    have e : (fun w : ℝ => ∫ v : ℝ, Real.fourierChar (-(v * w)) • (d v : ℂ)) = fun _ => E d 0 := by
      funext w
      rw [← congrFun cst ((-(2 * Real.pi * w) : ℝ) * Complex.I), E]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      rw [mul_comm]
      congr 2
      push_cast; ring
    rw [e] at rl
    exact tendsto_nhds_unique tendsto_const_nhds rl
  have : IsFiniteMeasure (M d) := isFiniteMeasure_withDensity_ofReal hd.2
  have : IsFiniteMeasure (M fun ξ => - d ξ) := isFiniteMeasure_withDensity_ofReal hn.2
  have me : M d = M fun ξ => - d ξ := by
    refine Measure.ext_of_complexMGF_id_eq (funext fun z => ?_)
    have := E_eq hd hs z
    rw [congrFun cst z, K] at this
    exact (sub_eq_zero.1 this.symm)
  have := (withDensity_eq_iff_of_sigmaFinite hd.1.aemeasurable.ennreal_ofReal
    hn.1.aemeasurable.ennreal_ofReal).1 me
  filter_upwards [this] with ξ hξ
  have h2 := congrArg ENNReal.toReal hξ
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at h2
  rcases le_total (d ξ) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)] at h2; simp; linarith
  · rw [max_eq_left h, max_eq_right (by linarith)] at h2; simp; linarith

lemma four {δ : ℝ} {d c : ℝ → ℝ} (hd : Integrable d) (hs : ∀ ξ, ξ ∉ Set.Icc (-δ) δ → d ξ = 0)
    (hc : Integrable c) (h : ∀ᵐ x : ℝ, ∫ ξ, d ξ * (c (x + ξ) - c x) = 0) (u : ℝ) :
    (∫ x : ℝ, Complex.exp (-(u * x) * Complex.I) * (c x : ℂ)) * (E d (u * Complex.I) - E d 0) = 0 := by
  set C : ℂ := ∫ x : ℝ, Complex.exp (-(u * x) * Complex.I) * (c x : ℂ) with hC
  have i1 : Integrable (fun p : ℝ × ℝ => (c (p.1 + p.2) : ℂ) * (d p.2 : ℂ)) (volume.prod volume) :=
    (measurePreserving_add_prod (volume : Measure ℝ) (volume : Measure ℝ)).integrable_comp_of_integrable
      (hc.ofReal.mul_prod hd.ofReal)
  have i2 : Integrable (fun p : ℝ × ℝ => (c p.1 : ℂ) * (d p.2 : ℂ)) (volume.prod volume) :=
    hc.ofReal.mul_prod hd.ofReal
  have nrm : ∀ x : ℝ, ‖Complex.exp (-(u * x) * Complex.I)‖ = 1 := fun x => by
    have := Complex.norm_exp_ofReal_mul_I (-(u * x)); push_cast at this; exact this
  have i3 : Integrable (Function.uncurry fun x ξ : ℝ => Complex.exp (-(u * x) * Complex.I) *
      ((c (x + ξ) : ℂ) * (d ξ : ℂ) - (c x : ℂ) * (d ξ : ℂ))) (volume.prod volume) := by
    refine (i1.sub i2).bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun p => (nrm p.1).le)
  have ic : ∀ g : ℝ → ℝ, Integrable g →
      Integrable fun x : ℝ => Complex.exp (-(u * x) * Complex.I) * (g x : ℂ) := fun g hg =>
    hg.ofReal.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun p => (nrm p).le)
  have l0 : ∫ x : ℝ, ∫ ξ : ℝ, Complex.exp (-(u * x) * Complex.I) *
      ((c (x + ξ) : ℂ) * (d ξ : ℂ) - (c x : ℂ) * (d ξ : ℂ)) = 0 := by
    rw [integral_eq_zero_of_ae]
    filter_upwards [h] with x hx
    rw [integral_const_mul]
    have : ∫ ξ : ℝ, ((c (x + ξ) : ℂ) * (d ξ : ℂ) - (c x : ℂ) * (d ξ : ℂ)) =
        ((∫ ξ, d ξ * (c (x + ξ) - c x) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      push_cast; ring
    rw [this, hx]; simp
  rw [integral_integral_swap i3] at l0
  have inner : ∀ ξ : ℝ, ∫ x : ℝ, Complex.exp (-(u * x) * Complex.I) *
      ((c (x + ξ) : ℂ) * (d ξ : ℂ) - (c x : ℂ) * (d ξ : ℂ)) =
      C * ((d ξ : ℂ) * Complex.exp (u * Complex.I * ξ) - (d ξ : ℂ) * Complex.exp (0 * ξ)) := by
    intro ξ
    have t1 : ∫ x : ℝ, Complex.exp (-(u * x) * Complex.I) * (c (x + ξ) : ℂ) =
        Complex.exp (u * Complex.I * ξ) * C := by
      rw [hC, ← integral_add_right_eq_self
        (fun x : ℝ => Complex.exp (-(u * x) * Complex.I) * (c x : ℂ)) ξ, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have e : ∀ x : ℝ, Complex.exp (-(u * x) * Complex.I) *
        ((c (x + ξ) : ℂ) * (d ξ : ℂ) - (c x : ℂ) * (d ξ : ℂ)) =
        (d ξ : ℂ) * (Complex.exp (-(u * x) * Complex.I) * (c (x + ξ) : ℂ) -
          Complex.exp (-(u * x) * Complex.I) * (c x : ℂ)) := fun x => by ring
    simp_rw [e]
    rw [integral_const_mul, integral_sub (ic _ (hc.comp_add_right ξ)) (ic _ hc), t1, ← hC]
    simp; ring
  simp_rw [inner] at l0
  rw [integral_const_mul, integral_sub (int_exp hd hs _) (int_exp hd hs _)] at l0
  exact l0

end P220111146

open P220111146 OMA.S_arxiv_2201_11146_c2 MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_11146_c2.main := by
  intro δ t c ω₁ ω₂ _ h1 h2 hc hm s1 s2
  set I := Set.Icc (-δ) δ with hI
  have mI : MeasurableSet I := measurableSet_Icc
  let w : (ℝ → ℝ) → ℝ → ℝ := fun ω => I.indicator ω
  have iw1 : Integrable (w ω₁) := (integrable_indicator_iff mI).2 h1
  have iw2 : Integrable (w ω₂) := (integrable_indicator_iff mI).2 h2
  let d : ℝ → ℝ := fun ξ => w ω₁ ξ - w ω₂ ξ
  have hd : Integrable d := iw1.sub iw2
  have hs : ∀ ξ, ξ ∉ Set.Icc (-δ) δ → d ξ = 0 := fun ξ h => by
    simp [d, w, Set.indicator_of_notMem (show ξ ∉ I from h)]
  have nl : ∀ ω x, nonlocal δ ω (fun y => c y t) x = ∫ ξ, w ω ξ * (c (x + ξ) t - c x t) := by
    intro ω x
    rw [nonlocal, ← integral_indicator mI]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    by_cases h : ξ ∈ I <;> simp [w, h]
  have slice : ∀ ω, Integrable (w ω) → ∀ᵐ x : ℝ, Integrable fun ξ => w ω ξ * (c (x + ξ) t - c x t) := by
    intro ω iw
    have i1 : Integrable (fun p : ℝ × ℝ => c (p.1 + p.2) t * w ω p.2) (volume.prod volume) :=
      (measurePreserving_add_prod (volume : Measure ℝ) (volume : Measure ℝ)).integrable_comp_of_integrable
        (hc.mul_prod iw)
    filter_upwards [(i1.sub (hc.mul_prod iw)).prod_right_ae] with x hx
    refine hx.congr (ae_of_all _ fun ξ => ?_)
    simp; ring
  have zero : ∀ᵐ x : ℝ, ∫ ξ, d ξ * (c (x + ξ) t - c x t) = 0 := by
    filter_upwards [s1, s2, slice ω₁ iw1, slice ω₂ iw2] with x a1 a2 b1 b2
    have := a1.unique a2
    rw [nl, nl, ← sub_eq_zero, ← integral_sub b1 b2] at this
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [d]; ring
  have key := four hd hs hc zero
  have cont : Continuous fun u : ℝ => ∫ x : ℝ, Complex.exp (-(u * x) * Complex.I) * (c x t : ℂ) := by
    refine continuous_of_dominated (bound := fun x => ‖c x t‖) ?_ ?_ hc.norm ?_
    · intro u
      exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hc.ofReal.1
    · intro u
      refine ae_of_all _ fun x => ?_
      have := Complex.norm_exp_ofReal_mul_I (-(u * x)); push_cast at this
      rw [norm_mul, this, one_mul, Complex.norm_real]
    · exact ae_of_all _ fun x => by fun_prop
  have ne : ∀ᶠ u : ℝ in 𝓝 0, (∫ x : ℝ, Complex.exp (-(u * x) * Complex.I) * (c x t : ℂ)) ≠ 0 := by
    refine cont.continuousAt.eventually_ne ?_
    have : (∫ x : ℝ, Complex.exp (-(((0 : ℝ) : ℂ) * x) * Complex.I) * (c x t : ℂ)) = ((∫ x, c x t : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]; simp
    rw [this]; exact_mod_cast hm
  have z := zero_of_const hd hs (ne.mono fun u hu => sub_eq_zero.1 ((mul_eq_zero.1 (key u)).resolve_left hu))
  filter_upwards [z] with ξ hξ hmem
  have : w ω₁ ξ - w ω₂ ξ = 0 := hξ
  simp only [w, Set.indicator_of_mem (show ξ ∈ I from hmem)] at this
  linarith
