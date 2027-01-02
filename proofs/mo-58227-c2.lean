import OMAStatements.S_mo_58227_c2
import Mathlib

namespace P58227
open OMA.S_mo_58227_c2 MeasureTheory Set
open scoped ENNReal NNReal ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma D_smooth {g : SpaceTime → E} (hg : ContDiff ℝ ∞ g) (v : SpaceTime) : ContDiff ℝ ∞ (D v g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma D_tsupport (g : SpaceTime → E) (v : SpaceTime) : tsupport (D v g) ⊆ tsupport g := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport _)
  by_contra h
  exact hz (by rw [D, fderiv_of_notMem_tsupport (𝕜 := ℝ) h]; rfl)

lemma D_test {T : ℝ} {g : SpaceTime → E} (hg : TestIn T g) (v : SpaceTime) : TestIn T (D v g) :=
  ⟨D_smooth hg.1 v, hg.2.1.of_isClosed_subset (isClosed_tsupport _) (D_tsupport g v),
    (D_tsupport g v).trans hg.2.2⟩

lemma test_sub {T : ℝ} {g h : SpaceTime → E} (hg : TestIn T g) (hh : TestIn T h) :
    TestIn T (g - h) :=
  ⟨hg.1.sub hh.1, hg.2.1.sub hh.2.1, (tsupport_sub g h).trans (union_subset hg.2.2 hh.2.2)⟩

lemma D_symm {g : SpaceTime → E} (hg : ContDiff ℝ ∞ g) (v w z : SpaceTime) :
    D v (D w g) z = D w (D v g) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have e : ∀ v w : SpaceTime, D v (D w g) z = fderiv ℝ (fderiv ℝ g) z v w := by
    intro v w
    change fderiv ℝ (fun y => fderiv ℝ g y w) z v = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]; simp
  rw [e, e]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)) v w

/-- scaling -/
noncomputable def L (R : ℝ) (hR : R ≠ 0) : SpaceTime ≃L[ℝ] SpaceTime :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 R⁻¹ (inv_ne_zero hR))).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (R⁻¹ ^ 2) (pow_ne_zero 2 (inv_ne_zero hR))))


variable {R : ℝ} (hR : 0 < R)

lemma L_apply (z : SpaceTime) : L R hR.ne' z = (R⁻¹ • z.1, (R⁻¹ ^ 2) * z.2) := by
  rfl

lemma D_comp {g : SpaceTime → E} (hg : ContDiff ℝ ∞ g) (v : SpaceTime) :
    D v (g ∘ L R hR.ne') = (D (L R hR.ne' v) g) ∘ L R hR.ne' := by
  funext z
  rw [D, fderiv_comp z (hg.differentiable (by simp) _) (L R hR.ne').differentiableAt, ContinuousLinearEquiv.fderiv]
  rfl

lemma D_smul_dir (g : SpaceTime → E) (c : ℝ) (v : SpaceTime) : D (c • v) g = c • D v g := by
  funext z; simp [D]

lemma D_smul {g : SpaceTime → E} (hg : ContDiff ℝ ∞ g) (c : ℝ) (v : SpaceTime) :
    D v (c • g) = c • D v g := by
  funext z
  rw [D, fderiv_const_smul (hg.differentiable (by simp) _)]; rfl

lemma D_space {g : SpaceTime → E} (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    D (eSpace i) (g ∘ L R hR.ne') = R⁻¹ • ((D (eSpace i) g) ∘ L R hR.ne') := by
  rw [D_comp hR hg, show L R hR.ne' (eSpace i) = R⁻¹ • eSpace i by
    rw [L_apply hR]; ext <;> simp [eSpace], D_smul_dir]; rfl

lemma D_time {g : SpaceTime → E} (hg : ContDiff ℝ ∞ g) :
    D eTime (g ∘ L R hR.ne') = (R⁻¹ ^ 2) • ((D eTime g) ∘ L R hR.ne') := by
  rw [D_comp hR hg, show L R hR.ne' eTime = (R⁻¹ ^ 2) • eTime by
    rw [L_apply hR]; ext <;> simp [eTime], D_smul_dir]; rfl

lemma comp_smooth {g : SpaceTime → E} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (g ∘ L R hR.ne') :=
  hg.comp (L R hR.ne').contDiff

lemma D_space2 {g : SpaceTime → E} (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    D (eSpace i) (D (eSpace i) (g ∘ L R hR.ne')) =
      (R⁻¹ ^ 2) • ((D (eSpace i) (D (eSpace i) g)) ∘ L R hR.ne') := by
  rw [D_space hR hg, D_smul (comp_smooth hR (D_smooth hg _)), D_space hR (D_smooth hg _), smul_smul, pow_two]

lemma mem_cyl (z : SpaceTime) : L R hR.ne' z ∈ (univ : Set (Fin 3 → ℝ)) ×ˢ Ioo (0 : ℝ) 1 ↔
    z ∈ (univ : Set (Fin 3 → ℝ)) ×ˢ Ioo (0 : ℝ) (R ^ 2) := by
  rw [L_apply hR]
  simp only [mem_prod, mem_univ, true_and, mem_Ioo, inv_pow]
  rw [inv_mul_eq_div, div_lt_one (by positivity), lt_div_iff₀ (by positivity), zero_mul]

lemma comp_test {g : SpaceTime → E} (hg : TestIn 1 g) : TestIn (R ^ 2) (g ∘ L R hR.ne') := by
  refine ⟨comp_smooth hR hg.1, hg.2.1.comp_homeomorph (L R hR.ne').toHomeomorph, ?_⟩
  have h := tsupport_comp_eq_preimage g (L R hR.ne').toHomeomorph
  intro z hz
  have h1 : z ∈ (L R hR.ne').toHomeomorph ⁻¹' tsupport g := h ▸ hz
  exact (mem_cyl hR z).1 (hg.2.2 h1)

lemma smul_test {T c : ℝ} {g : SpaceTime → E} (hg : TestIn T g) : TestIn T (c • g) := by
  have h : tsupport (c • g) ⊆ tsupport g := closure_mono (Function.support_const_smul_subset c g)
  exact ⟨hg.1.const_smul c, hg.2.1.of_isClosed_subset (isClosed_tsupport _) h, h.trans hg.2.2⟩

lemma nrm_eq {T : ℝ} {g : SpaceTime → E} (hg : TestIn T g) (q : ℝ≥0∞) :
    nrm q T g = eLpNorm g q volume :=
  eLpNorm_restrict_eq_of_support_subset ((subset_tsupport g).trans hg.2.2)

lemma scale (q : ℝ≥0∞) : ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧ ∀ g : SpaceTime → Fin 3 → ℝ, TestIn 1 g →
    nrm q (R ^ 2) (g ∘ L R hR.ne') = κ * nrm q 1 g := by
  have hdet : LinearMap.det ((L R hR.ne' : SpaceTime →L[ℝ] SpaceTime) : SpaceTime →ₗ[ℝ] SpaceTime) ≠ 0 :=
    (LinearEquiv.isUnit_det' (L R hR.ne').toLinearEquiv).ne_zero
  have : (volume : Measure SpaceTime).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure SpaceTime) hdet
  set c := ENNReal.ofReal |(LinearMap.det ((L R hR.ne' : SpaceTime →L[ℝ] SpaceTime) : SpaceTime →ₗ[ℝ] SpaceTime))⁻¹|
  have hc : c ≠ 0 := by simpa [c] using hdet
  have hc' : c ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨c ^ (1 / q).toReal, (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc) hc').ne', 
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc', fun g hg => ?_⟩
  rw [nrm_eq (comp_test hR hg), nrm_eq hg]
  have h1 := (L R hR.ne').toHomeomorph.measurableEmbedding.eLpNorm_map_measure (g := g) (p := q)
    (μ := (volume : Measure SpaceTime))
  have h2 : Measure.map (L R hR.ne').toHomeomorph (volume : Measure SpaceTime) = c • volume := hm
  rw [h2, eLpNorm_smul_measure_of_ne_zero hc] at h1
  exact h1.symm

noncomputable def base (ψ : SpaceTime → ℝ) : SpaceTime → Fin 3 → ℝ :=
  fun z => ![D (eSpace 1) ψ z, - D (eSpace 0) ψ z, 0]

lemma base_test {ψ : SpaceTime → ℝ} (h : TestIn 1 ψ) : TestIn 1 (base ψ) := by
  have hs : tsupport (base ψ) ⊆ tsupport ψ := by
    refine closure_minimal (fun z hz => ?_) (isClosed_tsupport _)
    by_contra h0
    refine hz ?_
    have : fderiv ℝ ψ z = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) h0
    funext i; fin_cases i <;> simp [base, D, this]
  refine ⟨contDiff_pi.2 fun i => ?_, h.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans h.2.2⟩
  fin_cases i
  · exact D_smooth h.1 _
  · exact (D_smooth h.1 _).neg
  · exact contDiff_const

lemma D_comp_i {u : SpaceTime → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u) (v z : SpaceTime) (i : Fin 3) :
    D v u z i = D v (fun y => u y i) z := by
  rw [D, D, fderiv_apply (𝕜 := ℝ) (hu.differentiable (by simp) z) i]
  rfl

lemma base_div {ψ : SpaceTime → ℝ} (h : TestIn 1 ψ) (z : SpaceTime) :
    ∑ i, D (eSpace i) (base ψ) z i = 0 := by
  simp only [D_comp_i (base_test h).1, Fin.sum_univ_three]
  have e0 : (fun y => base ψ y 0) = D (eSpace 1) ψ := rfl
  have e1 : (fun y => base ψ y 1) = (-1 : ℝ) • D (eSpace 0) ψ := by funext y; simp [base]
  have e2 : (fun y => base ψ y 2) = fun _ => 0 := rfl
  rw [e0, e1, e2, D_smul (D_smooth h.1 _), D_symm h.1 (eSpace 0)]
  simp [D]

lemma exists_psi : ∃ ψ : SpaceTime → ℝ, TestIn 1 ψ ∧ base ψ ≠ 0 := by
  let b : ContDiffBump ((0, 1/2) : SpaceTime) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  have hb : TestIn 1 b := by
    refine ⟨b.contDiff, b.hasCompactSupport, ?_⟩
    rw [b.tsupport_eq]
    intro z hz
    have h1 : dist z.2 (1/2) ≤ 1/4 := (le_max_right _ _).trans (Metric.mem_closedBall.1 hz)
    rw [Real.dist_eq, abs_le] at h1
    exact ⟨mem_univ _, by constructor <;> linarith [h1.1, h1.2]⟩
  refine ⟨b, hb, fun h0 => ?_⟩
  have h1 : ∀ z, D (eSpace 0) b z = 0 := fun z => by
    have := congrFun (congrFun h0 z) 1
    simpa [base] using this
  let γ : ℝ → SpaceTime := fun s => s • eSpace 0 + (0, 1/2)
  have h2 : ∀ s, HasDerivAt (fun s => b (γ s)) 0 s := by
    intro s
    have hγ : HasDerivAt γ (eSpace 0) s := by
      have h := ((hasDerivAt_id s).smul_const (eSpace 0)).add_const ((0, 1/2) : SpaceTime)
      rw [one_smul] at h; exact h
    have := ((hb.1.differentiable (by simp) (γ s)).hasFDerivAt).comp_hasDerivAt s hγ
    have e : fderiv ℝ (b : SpaceTime → ℝ) (γ s) (eSpace 0) = 0 := h1 (γ s)
    rwa [e] at this
  have h3 := is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt) (fun s => (h2 s).deriv) 0 1
  have h4 : b (γ 0) = 1 := by
    have : γ 0 = (0, 1/2) := by simp [γ]
    rw [this]; exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have h5 : b (γ 1) = 0 := by
    apply b.zero_of_le_dist
    have : dist ((γ 1).1 0) (0 : ℝ) ≤ dist (γ 1) (0, 1/2) :=
      (dist_le_pi_dist (γ 1).1 (0 : Fin 3 → ℝ) 0).trans (le_max_left _ _)
    have e : (γ 1).1 0 = 1 := by simp [γ, eSpace]
    rw [e] at this
    refine le_trans ?_ this
    change (1/4 : ℝ) ≤ _
    norm_num
  exact one_ne_zero (h4.symm.trans (h3.trans h5))

lemma zero_test (T : ℝ) : TestIn T (0 : SpaceTime → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

theorem low : ∀ q : ℝ≥0∞, 1 ≤ q → ∃ c : ℝ, 0 < c ∧ ∀ (T : ℝ) (C : ℝ≥0), 0 < T →
    Estimate 0 0 q T C → c * T ≤ C := by
  intro q hq
  obtain ⟨ψ, hψ, hne⟩ := exists_psi
  have hu := base_test hψ
  have hdiv := base_div hψ
  set u := base ψ
  have hf : TestIn 1 (D eTime u - (D (eSpace 0) (D (eSpace 0) u)) - (D (eSpace 1) (D (eSpace 1) u)) -
      (D (eSpace 2) (D (eSpace 2) u))) :=
    test_sub (test_sub (test_sub (D_test hu _) (D_test (D_test hu _) _)) (D_test (D_test hu _) _))
      (D_test (D_test hu _) _)
  set f := D eTime u - (D (eSpace 0) (D (eSpace 0) u)) - (D (eSpace 1) (D (eSpace 1) u)) -
      (D (eSpace 2) (D (eSpace 2) u)) with hfdef
  have mem : ∀ {g : SpaceTime → Fin 3 → ℝ}, TestIn 1 g → nrm q 1 g ≠ ⊤ := fun {g} hg => by
    rw [nrm_eq hg]
    exact (hg.1.continuous.memLp_of_hasCompactSupport hg.2.1).eLpNorm_ne_top
  have hu0 : nrm q 1 u ≠ 0 := by
    rw [nrm_eq hu, Ne, eLpNorm_eq_zero_iff hu.1.continuous.aestronglyMeasurable (by positivity)]
    intro h
    exact hne (Continuous.ae_eq_iff_eq volume hu.1.continuous continuous_const |>.1 h)
  have hU : 0 < (nrm q 1 u).toReal := ENNReal.toReal_pos hu0 (mem hu)
  have hF : 0 ≤ (nrm q 1 f).toReal := ENNReal.toReal_nonneg
  refine ⟨(nrm q 1 u).toReal / ((nrm q 1 f).toReal + 1), by positivity, fun T C hT hE => ?_⟩
  obtain ⟨R, hR, rfl⟩ : ∃ R : ℝ, 0 < R ∧ R ^ 2 = T := ⟨√T, Real.sqrt_pos.2 hT, Real.sq_sqrt hT.le⟩
  obtain ⟨κ, h0, h1, hκ⟩ := scale hR q
  have sol : IsSolution 0 0 (R ^ 2) (u ∘ L R hR.ne') 0 ((R⁻¹ ^ 2) • (f ∘ L R hR.ne')) := by
    intro z _
    constructor
    · simp only [Fin.sum_univ_three, D_time hR hu.1, D_space2 hR hu.1]
      have : (fun i => D (eSpace i) (0 : SpaceTime → ℝ) z) = 0 := by funext i; simp [D]
      rw [this]
      simp only [hfdef, Pi.smul_apply, Function.comp_apply, Pi.sub_apply, Pi.zero_apply, zero_smul,
        add_zero, smul_sub]
      abel
    · simp only [D_space hR hu.1, Pi.smul_apply, Function.comp_apply, ← Finset.smul_sum, hdiv, smul_zero]
  have h := hE _ _ _ (comp_test hR hu) (zero_test _) (smul_test (comp_test hR hf)) sol
  have h' := (le_add_self).trans h
  have e : nrm q (R ^ 2) ((R⁻¹ ^ 2) • (f ∘ L R hR.ne')) = ENNReal.ofReal (R⁻¹ ^ 2) * (κ * nrm q 1 f) := by
    rw [← hκ f hf, nrm, eLpNorm_const_smul, Real.enorm_of_nonneg (by positivity)]; rfl
  rw [e, hκ u hu] at h'
  have h2 : κ * nrm q 1 u ≤ κ * (C * (ENNReal.ofReal (R⁻¹ ^ 2) * nrm q 1 f)) := by
    refine h'.trans (le_of_eq ?_); ring
  have h3 := (ENNReal.mul_le_mul_iff_right h0 h1).1 h2
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mem hf))) h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.coe_toReal] at h4
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h5 : (nrm q 1 u).toReal * R ^ 2 ≤ C * (nrm q 1 f).toReal := by
    have := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ R ^ 2)
    refine this.trans (le_of_eq ?_)
    field_simp
  have h6 : (0 : ℝ) ≤ C := C.2
  nlinarith

theorem fin : ∀ q : ℝ≥0∞, 1 ≤ q → ∃ c : ℝ, 0 < c ∧
    (∀ (T : ℝ) (C : ℝ≥0), 0 < T → Estimate 0 0 q T C → c * T ≤ C) ∧
    ∀ T : ℝ, 1 / c < T → ¬ Estimate 0 0 q T 1 := by
  intro q hq
  obtain ⟨c, hc, h⟩ := low q hq
  refine ⟨c, hc, h, fun T hT hE => ?_⟩
  have := h T 1 ((by positivity : 0 < 1 / c).trans hT) hE
  rw [div_lt_iff₀ hc] at hT
  simp at this; linarith
end P58227

theorem OMA.solution : type_of% @OMA.S_mo_58227_c2.main := P58227.fin
