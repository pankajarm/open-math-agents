import OMAStatements.S_arxiv_2601_14193_c2
import Mathlib

namespace CircleRep

open OMA.S_arxiv_2601_14193_c2 MeasureTheory Real Set Filter Topology

/-- normalised Lebesgue measure on `(0, 2π]` -/
noncomputable def m : Measure ℝ := (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ioc 0 (2 * π))

lemma tpp : (0 : ℝ) < 2 * π := by positivity

instance : IsProbabilityMeasure m := by
  constructor
  rw [m, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using Real.pi_pos) ENNReal.ofReal_ne_top

lemma int_m (f : ℝ → ℂ) : ∫ x, f x ∂m = ((2 * π)⁻¹ : ℝ) • ∫ x in (0 : ℝ)..(2 * π), f x := by
  rw [m, integral_smul_measure, intervalIntegral.integral_of_le tpp.le,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal tpp.le]

lemma integrable_m {E : Type} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f) :
    Integrable f m := by
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (by simpa using Real.pi_pos))
  exact (hf.integrableOn_Icc).mono_set Ioc_subset_Icc_self

lemma cz (k : ℤ) : Continuous fun z : Circle => ((z ^ k : Circle) : ℂ) :=
  continuous_subtype_val.comp (continuous_zpow k)

/-- the characters -/
noncomputable def e (k : ℤ) : C(Circle, ℂ) := ⟨fun z => ((z ^ k : Circle) : ℂ), cz k⟩

lemma cexp : Continuous fun θ : ℝ => Circle.exp θ := Circle.exp.continuous

lemma cf (k : ℤ) (f : C(Circle, ℂ)) :
    Continuous fun θ : ℝ => ((Circle.exp θ ^ k : Circle) : ℂ) * f (Circle.exp θ) :=
  ((cz k).comp cexp).mul (f.continuous.comp cexp)

lemma e_apply (k : ℤ) (z : Circle) : e k z = ((z ^ k : Circle) : ℂ) := rfl

/-- Fourier coefficients -/
noncomputable def c (k : ℤ) (f : C(Circle, ℂ)) : ℂ :=
  ∫ θ, ((Circle.exp θ ^ (-k) : Circle) : ℂ) * f (Circle.exp θ) ∂m

lemma shift (f : Circle → ℂ) (φ : ℝ) :
    ∫ θ, f (Circle.exp (θ + φ)) ∂m = ∫ θ, f (Circle.exp θ) ∂m := by
  rw [int_m, int_m, intervalIntegral.integral_comp_add_right (fun x => f (Circle.exp x))]
  congr 1
  have hp : Function.Periodic (fun x : ℝ => f (Circle.exp x)) (2 * π) := fun x => by
    simp only [Circle.periodic_exp x]
  have := hp.intervalIntegral_add_eq φ 0
  simpa [add_comm] using this

lemma c_add (k : ℤ) (f g : C(Circle, ℂ)) : c k (f + g) = c k f + c k g := by
  unfold c
  rw [← integral_add (integrable_m (cf _ f)) (integrable_m (cf _ g))]
  congr 1; ext θ; simp [mul_add]

lemma c_smul (k : ℤ) (a : ℂ) (f : C(Circle, ℂ)) : c k (a • f) = a * c k f := by
  unfold c
  rw [← integral_const_mul]
  congr 1; ext θ; simp; ring

lemma c_norm (k : ℤ) (f : C(Circle, ℂ)) : ‖c k f‖ ≤ ‖f‖ := by
  unfold c
  have h := norm_integral_le_of_norm_le_const (μ := m) (C := ‖f‖)
    (f := fun θ => ((Circle.exp θ ^ (-k) : Circle) : ℂ) * f (Circle.exp θ))
    (Eventually.of_forall fun θ => by
      rw [norm_mul, Circle.norm_coe, one_mul]; exact f.norm_coe_le_norm _)
  simpa using h

/-- the Fourier coefficient as a continuous functional -/
noncomputable def cL (k : ℤ) : C(Circle, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous ⟨⟨c k, c_add k⟩, c_smul k⟩ 1 (fun f => by simpa using c_norm k f)

lemma cL_apply (k : ℤ) (f : C(Circle, ℂ)) : cL k f = c k f := rfl

lemma c_e (k l : ℤ) : c k (e l) = if k = l then 1 else 0 := by
  have h1 : c k (e l) = ∫ θ, ((Circle.exp θ ^ (l - k) : Circle) : ℂ) ∂m := by
    unfold c; congr 1; ext θ
    rw [e_apply, ← Circle.coe_mul, ← zpow_add]; congr 2; ring
  rw [h1]
  split_ifs with h
  · subst h; simp
  · have hn : ((l - k : ℤ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast sub_ne_zero.2 (Ne.symm h)) Complex.I_ne_zero
    have h2 : ∀ θ : ℝ, ((Circle.exp θ ^ (l - k) : Circle) : ℂ) =
        Complex.exp (((l - k : ℤ) : ℂ) * Complex.I * θ) := by
      intro θ
      rw [Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; ring
    simp_rw [h2]
    rw [int_m, integral_exp_mul_complex hn]
    have h3 : Complex.exp (((l - k : ℤ) : ℂ) * Complex.I * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨l - k, by push_cast; ring⟩
    rw [h3]; simp

/-- trigonometric polynomials are dense -/
lemma dense_e (V : Submodule ℂ C(Circle, ℂ)) (hV : IsClosed (V : Set C(Circle, ℂ)))
    (h : ∀ k, e k ∈ V) (f : C(Circle, ℂ)) : f ∈ V := by
  let h' : C(Circle, AddCircle (2 * π)) := ⟨AddCircle.homeomorphCircle'.symm,
    AddCircle.homeomorphCircle'.symm.continuous⟩
  let Ψ := (ContinuousMap.compRightAlgHom ℂ ℂ h').toLinearMap
  have hΨ : ∀ F z, Ψ F z = F (AddCircle.homeomorphCircle'.symm z) := fun F z => rfl
  have hc : IsClosed ((V.comap Ψ : Submodule ℂ C(AddCircle (2 * π), ℂ)) :
      Set C(AddCircle (2 * π), ℂ)) :=
    hV.preimage (ContinuousMap.compRightAlgHom_continuous ℂ ℂ h')
  have hfact : Fact (0 < 2 * π) := ⟨tpp⟩
  have hle : (Submodule.span ℂ (range <| @fourier (2 * π))).topologicalClosure ≤ V.comap Ψ := by
    refine Submodule.topologicalClosure_minimal _ ?_ hc
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    show Ψ (fourier k) ∈ V
    have : Ψ (fourier k) = e k := by
      ext z
      obtain ⟨x, rfl⟩ := AddCircle.homeomorphCircle'.surjective z
      rw [hΨ, Homeomorph.symm_apply_apply, fourier_apply, AddCircle.toCircle_zsmul, e_apply]
      congr 2
      induction x using QuotientAddGroup.induction_on with
      | H x =>
        rw [AddCircle.toCircle_apply_mk, AddCircle.homeomorphCircle'_apply_mk,
          div_self tpp.ne', one_mul]
    rw [this]; exact h k
  rw [span_fourier_closure_eq_top] at hle
  have h1 : (f.comp ⟨AddCircle.homeomorphCircle', AddCircle.homeomorphCircle'.continuous⟩) ∈
    V.comap Ψ := hle trivial
  have h2 : Ψ (f.comp ⟨AddCircle.homeomorphCircle', AddCircle.homeomorphCircle'.continuous⟩)
      = f := by
    ext z; rw [hΨ]
    exact congrArg f (AddCircle.homeomorphCircle'.apply_symm_apply z)
  rw [← h2]; exact h1

lemma exists_coeff {f : C(Circle, ℂ)} (hf : f ≠ 0) : ∃ k, c k f ≠ 0 := by
  by_contra hno
  push Not at hno
  let Λ : C(Circle, ℂ) →L[ℂ] ℂ := (cL 0).comp ((ContinuousLinearMap.mul ℂ C(Circle, ℂ)).flip f)
  have hΛ : ∀ g, Λ g = c 0 (g * f) := fun g => rfl
  have h1 : star f ∈ LinearMap.ker (Λ : C(Circle, ℂ) →ₗ[ℂ] ℂ) := by
    refine dense_e _ (ContinuousLinearMap.isClosed_ker Λ) (fun k => ?_) _
    rw [LinearMap.mem_ker]
    show Λ (e k) = 0
    rw [hΛ, ← hno (-k)]
    unfold c
    congr 1; ext θ
    simp [e_apply]
  have h2 : c 0 (star f * f) = 0 := h1
  obtain ⟨z, hz⟩ : ∃ z, f z ≠ 0 := by
    by_contra h; push Not at h; exact hf (ContinuousMap.ext h)
  have h3 : c 0 (star f * f) = (((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
      ‖f (Circle.exp θ)‖ ^ 2 : ℝ) : ℂ) := by
    unfold c
    rw [int_m, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal, Complex.real_smul]
    congr 2; ext θ
    simp [← Complex.conj_mul']
  have h4 : 0 < ∫ θ in (0 : ℝ)..(2 * π), ‖f (Circle.exp θ)‖ ^ 2 := by
    obtain ⟨t, ht, htz⟩ := Circle.periodic_exp.exists_mem_Ico₀ tpp z.val.arg
    rw [Circle.exp_arg] at htz
    refine intervalIntegral.integral_pos tpp
      ((f.continuous.comp cexp).norm.pow 2).continuousOn (fun x _ => by positivity)
      ⟨t, Ico_subset_Icc_self ht, ?_⟩
    rw [← htz]
    have := norm_pos_iff.2 hz
    positivity
  rw [h3] at h2
  have h5 := Complex.ofReal_eq_zero.1 h2
  have h6 : (0 : ℝ) < (2 * π)⁻¹ := by positivity
  exact (mul_pos h6 h4).ne' h5

lemma r_one {a : ℂ} (ha : ‖a‖ = 1) {w : Circle} {r : ℝ} (hr : 0 < r) (h : a = r * w) :
    r = 1 := by
  rw [h, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr] at ha
  exact ha

/-- Fourier projection stays in a closed invariant subspace -/
lemma proj_mem {W : Submodule ℂ C(Circle, ℂ)} (hW : IsClosedInvariant W) {f : C(Circle, ℂ)}
    (hf : f ∈ W) (k : ℤ) : c k f • e k ∈ W := by
  let G : C(ℝ, C(Circle, ℂ)) := ContinuousMap.curry
    ⟨fun p : ℝ × Circle => ((Circle.exp p.1 ^ (-k) : Circle) : ℂ) * f (Circle.exp p.1 * p.2),
      (((cz (-k)).comp cexp).comp continuous_fst).mul
        (f.continuous.comp ((cexp.comp continuous_fst).mul continuous_snd))⟩
  have hG : ∀ θ z, G θ z = ((Circle.exp θ ^ (-k) : Circle) : ℂ) * f (Circle.exp θ * z) :=
    fun θ z => rfl
  have hGm : ∀ θ, G θ ∈ W := by
    intro θ
    let g : C(Circle, ℂ) := f.comp ⟨fun z => Circle.exp θ * z, by fun_prop⟩
    have hg : g ∈ W := by
      refine hW.2 (rotation (Circle.exp θ)).toLinearEquiv f g hf ?_
      intro z w r hr h
      have h' : ((Circle.exp θ : Circle) : ℂ) * z = r * w := by simpa using h
      have hr1 : r = 1 := r_one (by rw [norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul]) hr h'
      subst hr1
      have hw : Circle.exp θ * z = w := by
        ext; push_cast; simpa using h'
      show f (Circle.exp θ * z) = _
      rw [hw]; simp
    have : G θ = ((Circle.exp θ ^ (-k) : Circle) : ℂ) • g := by
      ext z; rw [hG]; rfl
    rw [this]; exact W.smul_mem _ hg
  have hi : Integrable (fun θ => G θ) m := integrable_m G.continuous
  have hmem : ∫ θ, G θ ∂m ∈ W :=
    (W.restrictScalars ℝ).convex.integral_mem hW.1 (Eventually.of_forall hGm) hi
  have heq : ∫ θ, G θ ∂m = c k f • e k := by
    ext z
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective z
    rw [ContinuousMap.integral_apply hi]
    have h1 := shift (fun w => ((((w * (Circle.exp φ)⁻¹) ^ (-k) : Circle)) : ℂ) * f w) φ
    have h2 : ∫ θ, G θ (Circle.exp φ) ∂m = ∫ θ, ((((Circle.exp (θ + φ) * (Circle.exp φ)⁻¹) ^ (-k) :
        Circle)) : ℂ) * f (Circle.exp (θ + φ)) ∂m := by
      congr 1; ext θ
      rw [hG, Circle.exp_add, mul_inv_cancel_right]
    rw [h2, h1, ContinuousMap.smul_apply, smul_eq_mul, e_apply]
    unfold c
    rw [← integral_mul_const]
    congr 1; ext θ
    rw [mul_zpow, inv_zpow', neg_neg, Circle.coe_mul]; ring
  rw [← heq]; exact hmem

lemma e_mem {W : Submodule ℂ C(Circle, ℂ)} (hW : IsClosedInvariant W) {f : C(Circle, ℂ)}
    (hf : f ∈ W) {k : ℤ} (hk : c k f ≠ 0) : e k ∈ W := by
  have := W.smul_mem (c k f)⁻¹ (proj_mem hW hf k)
  rwa [smul_smul, inv_mul_cancel₀ hk, one_smul] at this

lemma e_neg {W : Submodule ℂ C(Circle, ℂ)} (hW : IsClosedInvariant W) {k : ℤ}
    (hk : e k ∈ W) : e (-k) ∈ W := by
  refine hW.2 Complex.conjLIE.toLinearEquiv (e k) (e (-k)) hk ?_
  intro z w r hr h
  have h' : (starRingEnd ℂ) (z : ℂ) = r * w := by simpa using h
  have hr1 : r = 1 := r_one (by rw [Complex.norm_conj, Circle.norm_coe]) hr h'
  subst hr1
  have hw : z⁻¹ = w := by
    ext; rw [Circle.coe_inv_eq_conj]; simpa using h'
  rw [e_apply, e_apply, ← hw]; simp

/-- squared norm of `z + t z̄` for `‖z‖ = 1` -/
noncomputable def S (t : ℝ) (z : Circle) : ℝ := 1 + t ^ 2 + 2 * t * ((z : ℂ) ^ 2).re

noncomputable def N (t : ℝ) (z : Circle) : ℂ := z + t * (starRingEnd ℂ) z

lemma N_ne {t : ℝ} (ht : |t| < 1) (z : Circle) : N t z ≠ 0 := by
  intro h
  have h1 : (z : ℂ) = -(t * (starRingEnd ℂ) z) := eq_neg_of_add_eq_zero_left h
  have h2 := congrArg norm h1
  rw [norm_neg, norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs] at h2
  linarith

lemma S_eq (t : ℝ) (z : Circle) : S t z = ‖N t z‖ ^ 2 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, S, N]
  simp [pow_two]
  linear_combination (-1 - t ^ 2) * h

lemma S_pos {t : ℝ} (ht : |t| < 1) (z : Circle) : 0 < S t z := by
  rw [S_eq]; have := norm_pos_iff.2 (N_ne ht z); positivity

/-- the linear map `z ↦ z + t z̄` -/
noncomputable def B (t : ℝ) (ht : |t| < 1) : ℂ ≃ₗ[ℝ] ℂ :=
  LinearEquiv.ofInjectiveEndo
    { toFun := fun z => z + t * (starRingEnd ℂ) z
      map_add' := fun x y => by rw [map_add]; ring
      map_smul' := fun a x => by
        simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, RingHom.id_apply]; ring }
    (by
      rw [injective_iff_map_eq_zero]
      intro z h
      have h1 : z = -(t * (starRingEnd ℂ) z) := eq_neg_of_add_eq_zero_left h
      have h2 := congrArg norm h1
      rw [norm_neg, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs] at h2
      by_contra hz
      have := norm_pos_iff.2 hz
      nlinarith)

lemma B_apply (t : ℝ) (ht : |t| < 1) (z : Circle) : B t ht z = N t z := rfl

noncomputable def pw (k : ℤ) : ℝ := -((k : ℝ) + 2) / 2

noncomputable def gf (k : ℤ) (t : ℝ) (z : Circle) : ℂ := N t z ^ k * ((S t z ^ pw k : ℝ) : ℂ)

lemma N_cont : Continuous fun p : ℝ × Circle => N p.1 p.2 := by unfold N; fun_prop

lemma S_cont : Continuous fun p : ℝ × Circle => S p.1 p.2 := by unfold S; fun_prop

lemma gf_cont (k : ℤ) {t : ℝ} (ht : |t| < 1) : Continuous (gf k t) := by
  have h1 : Continuous fun z : Circle => N t z := N_cont.comp (Continuous.prodMk_right t)
  have h2 : Continuous fun z : Circle => S t z := S_cont.comp (Continuous.prodMk_right t)
  exact (h1.zpow₀ k fun z => Or.inl (N_ne ht z)).mul
    (Complex.continuous_ofReal.comp (h2.rpow_const fun z => Or.inl (S_pos ht z).ne'))

noncomputable def gC (k : ℤ) (t : ℝ) (ht : |t| < 1) : C(Circle, ℂ) := ⟨gf k t, gf_cont k ht⟩

lemma gC_mem {W : Submodule ℂ C(Circle, ℂ)} (hW : IsClosedInvariant W) {k : ℤ}
    (hk : e k ∈ W) (t : ℝ) (ht : |t| < 1) : gC k t ht ∈ W := by
  refine hW.2 (B t ht) (e k) _ hk ?_
  intro z w r hr h
  rw [B_apply] at h
  have hr1 : ‖N t z‖ = r := by
    rw [h, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hS : S t z ^ pw k = r ^ (-(k + 2) : ℤ) := by
    rw [S_eq, hr1, ← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_intCast]
    congr 1; unfold pw; push_cast; ring
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  show N t z ^ k * ((S t z ^ pw k : ℝ) : ℂ) = ((w ^ k : Circle) : ℂ) / (r : ℂ) ^ 2
  rw [hS, h, mul_zpow, Circle.coe_zpow, Complex.ofReal_zpow, neg_add, zpow_add₀ hrc, zpow_neg,
    zpow_neg]
  have h3 := zpow_ne_zero k hrc
  field_simp

/-- the derivative in `t` of the moved character -/
noncomputable def gd (k : ℤ) (t : ℝ) (z : Circle) : ℂ :=
  (starRingEnd ℂ) z * (k * N t z ^ (k - 1)) * ((S t z ^ pw k : ℝ) : ℂ) +
    N t z ^ k * (((2 * t + 2 * ((z : ℂ) ^ 2).re) * pw k * S t z ^ (pw k - 1) : ℝ) : ℂ)

lemma gf_deriv (k : ℤ) {t : ℝ} (ht : |t| < 1) (z : Circle) :
    HasDerivAt (fun t => gf k t z) (gd k t z) t := by
  have h1 : HasDerivAt (fun t : ℝ => N t z) ((starRingEnd ℂ) z) t := by
    unfold N
    have h := ((hasDerivAt_id t).ofReal_comp.mul_const ((starRingEnd ℂ) (z : ℂ))).const_add (z : ℂ)
    simpa using h
  have h2 : HasDerivAt (fun t : ℝ => S t z) (2 * t + 2 * ((z : ℂ) ^ 2).re) t := by
    unfold S
    have h := ((hasDerivAt_pow 2 t).const_add 1).add
      (((hasDerivAt_id' t).const_mul 2).mul_const ((z : ℂ) ^ 2).re)
    exact h.congr_deriv (by norm_num)
  have h3 : HasDerivAt (fun t : ℝ => N t z ^ k) ((starRingEnd ℂ) z * (k * N t z ^ (k - 1))) t := by
    have h := (hasDerivAt_zpow k (N t z) (Or.inl (N_ne ht z))).scomp t h1
    simpa [Function.comp_def] using h
  have h4 := (h2.rpow_const (p := pw k) (Or.inl (S_pos ht z).ne')).ofReal_comp
  exact h3.mul h4

lemma gd_cont (k : ℤ) :
    ContinuousOn (fun p : ℝ × Circle => gd k p.1 p.2) {p | |p.1| < 1} := by
  have hN : ∀ j : ℤ, ContinuousOn (fun p : ℝ × Circle => N p.1 p.2 ^ j) {p | |p.1| < 1} :=
    fun j => N_cont.continuousOn.zpow₀ j fun p hp => Or.inl (N_ne hp _)
  have hS : ∀ q : ℝ, ContinuousOn (fun p : ℝ × Circle => S p.1 p.2 ^ q) {p | |p.1| < 1} :=
    fun q => S_cont.continuousOn.rpow_const fun p hp => Or.inl (S_pos hp _).ne'
  unfold gd
  refine ContinuousOn.add (ContinuousOn.mul (ContinuousOn.mul (by fun_prop)
    (continuousOn_const.mul (hN _))) (Complex.continuous_ofReal.comp_continuousOn (hS _)))
    ((hN _).mul (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.mul (by fun_prop) (hS _))))

lemma gd_zero (k : ℤ) (z : Circle) :
    gd k 0 z = ((k - 2 : ℤ) : ℂ) / 2 * e (k - 2) z - ((k + 2 : ℤ) : ℂ) / 2 * e (k + 2) z := by
  have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  have hc : (starRingEnd ℂ) (z : ℂ) = (z : ℂ)⁻¹ := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
  have hN : N 0 z = z := by simp [N]
  have hS : S 0 z = 1 := by simp [S]
  have hre : ((2 * ((z : ℂ) ^ 2).re : ℝ) : ℂ) = (z : ℂ) ^ 2 + ((z : ℂ)⁻¹) ^ 2 := by
    rw [← hc, ← map_pow, Complex.add_conj]
  have h1 : (z : ℂ) ^ (k - 1) = z ^ k * (z : ℂ)⁻¹ := by rw [zpow_sub₀ hz, zpow_one]; rfl
  have h2 : (z : ℂ) ^ (k - 2) = z ^ k * ((z : ℂ)⁻¹) ^ 2 := by
    rw [zpow_sub₀ hz, div_eq_mul_inv, inv_pow]; norm_cast
  have h3 : (z : ℂ) ^ (k + 2) = z ^ k * (z : ℂ) ^ 2 := by rw [zpow_add₀ hz]; norm_cast
  rw [gd, hN, hS, Real.one_rpow, Real.one_rpow, e_apply, e_apply, Circle.coe_zpow, Circle.coe_zpow,
    h1, h2, h3, hc, mul_zero, zero_add, mul_one, Complex.ofReal_mul, hre]
  unfold pw
  push_cast
  ring

lemma boost {W : Submodule ℂ C(Circle, ℂ)} (hW : IsClosedInvariant W) {k : ℤ}
    (hk : e k ∈ W) (l : ℤ)
    (hl : c l ((((k - 2 : ℤ) : ℂ) / 2) • e (k - 2) + (-(((k + 2 : ℤ) : ℂ) / 2)) • e (k + 2)) ≠ 0) :
    e l ∈ W := by
  have hhalf : ∀ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), |t| < 1 := fun t ht => by
    rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hnhds : Ioo (-(1 / 2) : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨C, hC⟩ : ∃ C, ∀ p ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ (univ : Set Circle),
      ‖gd k p.1 p.2‖ ≤ C := by
    refine (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
      ((gd_cont k).mono fun p hp => ?_)
    have := hp.1
    show |p.1| < 1
    rw [abs_lt]; constructor <;> linarith [this.1, this.2]
  have hu : ∀ θ : ℝ, ‖((Circle.exp θ ^ (-l) : Circle) : ℂ)‖ = 1 := fun θ => Circle.norm_coe _
  have hcu : Continuous fun θ : ℝ => ((Circle.exp θ ^ (-l) : Circle) : ℂ) := (cz _).comp cexp
  have hgd0 : gd k 0 = fun z => ((((k - 2 : ℤ) : ℂ) / 2) • e (k - 2) +
      (-(((k + 2 : ℤ) : ℂ) / 2)) • e (k + 2)) z := by
    ext z; rw [gd_zero]; simp; ring
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := m) (𝕜 := ℝ)
    (F := fun t θ => ((Circle.exp θ ^ (-l) : Circle) : ℂ) * gf k t (Circle.exp θ))
    (F' := fun t θ => ((Circle.exp θ ^ (-l) : Circle) : ℂ) * gd k t (Circle.exp θ))
    (x₀ := 0) (bound := fun _ => C) hnhds
    (by
      filter_upwards [hnhds] with t ht
      exact (hcu.mul ((gf_cont k (hhalf t ht)).comp cexp)).aestronglyMeasurable)
    (integrable_m (hcu.mul ((gf_cont k (by simp)).comp cexp)))
    (by
      rw [hgd0]
      exact (cf _ _).aestronglyMeasurable)
    (Eventually.of_forall fun θ t ht => by
      rw [norm_mul, hu, one_mul]
      exact hC (t, Circle.exp θ) ⟨Ioo_subset_Icc_self ht, mem_univ _⟩)
    (integrable_const C)
    (Eventually.of_forall fun θ t ht => (gf_deriv k (hhalf t ht) _).const_mul _)).2
  by_contra hno
  have hz : (fun t => ∫ θ, ((Circle.exp θ ^ (-l) : Circle) : ℂ) * gf k t (Circle.exp θ) ∂m)
      =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hnhds] with t ht
    by_contra h
    exact hno (e_mem hW (gC_mem hW hk t (hhalf t ht)) (k := l) h)
  have h0 := (hD.congr_of_eventuallyEq hz.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  apply hl
  rw [← h0, hgd0]
  rfl

lemma up {W : Submodule ℂ C(Circle, ℂ)} (hW : IsClosedInvariant W) {k : ℤ}
    (hk : e k ∈ W) (h : k + 2 ≠ 0) : e (k + 2) ∈ W := by
  refine boost hW hk _ ?_
  rw [c_add, c_smul, c_smul, c_e, c_e, if_neg (by omega), if_pos rfl]
  have : ((k + 2 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h
  simpa using this

lemma down {W : Submodule ℂ C(Circle, ℂ)} (hW : IsClosedInvariant W) {k : ℤ}
    (hk : e k ∈ W) (h : k - 2 ≠ 0) : e (k - 2) ∈ W := by
  refine boost hW hk _ ?_
  rw [c_add, c_smul, c_smul, c_e, c_e, if_pos rfl, if_neg (by omega)]
  have : ((k - 2 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h
  simpa using this

lemma all_same {W : Submodule ℂ C(Circle, ℂ)} (hW : IsClosedInvariant W) (a : ℕ) (ha : 0 < a)
    (ha2 : a ≤ 2) {j : ℤ} (hj : e j ∈ W) (hj0 : j ≠ 0) (hpar : (2 : ℤ) ∣ j - a) :
    ∀ i : ℤ, i ≠ 0 → (2 : ℤ) ∣ i - a → e i ∈ W := by
  have hdown : ∀ n : ℕ, e ((a : ℤ) + 2 * n) ∈ W → e (a : ℤ) ∈ W := by
    intro n
    induction n with
    | zero => intro h; simpa using h
    | succ n ih =>
      intro h
      apply ih
      have := down hW h (by push_cast; omega)
      rwa [show (a : ℤ) + 2 * ((n + 1 : ℕ) : ℤ) - 2 = a + 2 * n by push_cast; ring] at this
  have hup : ∀ n : ℕ, e (a : ℤ) ∈ W → e ((a : ℤ) + 2 * n) ∈ W := by
    intro n h
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have := up hW ih (by omega)
      rwa [show (a : ℤ) + 2 * (n : ℤ) + 2 = a + 2 * ((n + 1 : ℕ) : ℤ) by push_cast; ring] at this
  have hpos : ∀ i : ℤ, i ≠ 0 → (2 : ℤ) ∣ i - a → ∃ n : ℕ, i = a + 2 * n ∨ -i = a + 2 * n := by
    intro i hi hd
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨((-i - a) / 2).toNat, by right; omega⟩
    · exact ⟨((i - a) / 2).toNat, by left; omega⟩
  have hbase : e (a : ℤ) ∈ W := by
    obtain ⟨n, hn | hn⟩ := hpos j hj0 hpar
    · exact hdown n (hn ▸ hj)
    · exact hdown n (hn ▸ e_neg hW hj)
  intro i hi hd
  obtain ⟨n, hn | hn⟩ := hpos i hi hd
  · rw [hn]; exact hup n hbase
  · have := e_neg hW (hup n hbase)
    rwa [← hn, neg_neg] at this

/-- reflection `f(-z)` -/
noncomputable def R : C(Circle, ℂ) →ₗ[ℂ] C(Circle, ℂ) :=
  (ContinuousMap.compRightAlgHom ℂ ℂ (⟨fun z => -z, continuous_neg⟩ : C(Circle, Circle))).toLinearMap

lemma R_apply (f : C(Circle, ℂ)) (z : Circle) : R f z = f (-z) := rfl

lemma R_cont : Continuous R := ContinuousMap.compRightAlgHom_continuous ℂ ℂ _

lemma R_e (k : ℤ) : R (e k) = (-1 : ℂ) ^ k • e k := by
  ext z
  rw [R_apply, ContinuousMap.smul_apply, smul_eq_mul, e_apply, e_apply, Circle.coe_zpow,
    Circle.coe_zpow, Circle.coe_neg, ← mul_zpow, neg_one_mul]

lemma total_eq (f : C(Circle, ℂ)) : total f = 0 ↔ c 0 f = 0 := by
  have h : c 0 f = ((2 * π)⁻¹ : ℝ) • total f := by
    unfold c total; rw [int_m]; simp
  rw [h, smul_eq_zero]
  have : ((2 * π)⁻¹ : ℝ) ≠ 0 := by positivity
  simp [this]

lemma par_even {k : ℤ} (h : IsEven (e k)) : Even k := by
  by_contra hk
  rw [Int.not_even_iff_odd] at hk
  have h1 := h 1
  rw [← R_apply, R_e, ContinuousMap.smul_apply, hk.neg_one_zpow, e_apply] at h1
  norm_num at h1

lemma par_odd {k : ℤ} (h : IsOdd (e k)) : Odd k := by
  by_contra hk
  rw [Int.not_odd_iff_even] at hk
  have h1 := h 1
  rw [← R_apply, R_e, ContinuousMap.smul_apply, hk.neg_one_zpow, e_apply] at h1
  norm_num at h1

end CircleRep

open CircleRep OMA.S_arxiv_2601_14193_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2601_14193_c2.main := by
  intro W hW
  constructor
  · intro hev
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    right
    obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff W).1 hbot
    obtain ⟨k, hk⟩ := exists_coeff hf0
    have hkW := e_mem hW hf hk
    have hj : ∃ j : ℤ, e j ∈ W ∧ j ≠ 0 ∧ (2 : ℤ) ∣ j - (2 : ℕ) := by
      have hke := par_even (hev _ hkW)
      by_cases h0 : k = 0
      · subst h0
        exact ⟨0 + 2, up hW hkW (by norm_num), by norm_num, by norm_num⟩
      · obtain ⟨b, hb⟩ := hke
        exact ⟨k, hkW, h0, by push_cast; omega⟩
    obtain ⟨j, hjW, hj0, hj2⟩ := hj
    have hall := all_same hW 2 (by norm_num) le_rfl hjW hj0 hj2
    have hR2 : ∀ f, IsEven f → f + R f = (2 : ℂ) • f := by
      intro f hf
      ext z
      rw [ContinuousMap.add_apply, R_apply, hf z, ContinuousMap.smul_apply, smul_eq_mul]; ring
    by_cases h0 : e 0 ∈ W
    · right
      intro f
      refine ⟨hev f, fun hfe => ?_⟩
      have h1 : f ∈ W.comap (LinearMap.id + R) := by
        refine dense_e _ (hW.1.preimage (continuous_id.add R_cont)) (fun i => ?_) f
        show e i + R (e i) ∈ W
        rw [R_e]
        rcases Int.even_or_odd i with hi | hi
        · rw [hi.neg_one_zpow, one_smul]
          have : e i ∈ W := by
            by_cases hi0 : i = 0
            · rw [hi0]; exact h0
            · obtain ⟨b, hb⟩ := hi
              exact hall i hi0 (by push_cast; omega)
          exact W.add_mem this this
        · rw [hi.neg_one_zpow, neg_one_smul, add_neg_cancel]; exact W.zero_mem
      have h2 : f + R f ∈ W := h1
      rw [hR2 f hfe] at h2
      have := W.smul_mem (2 : ℂ)⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this
    · left
      intro f
      constructor
      · intro hfW
        refine ⟨hev f hfW, (total_eq f).2 ?_⟩
        by_contra h
        exact h0 (e_mem hW hfW h)
      · rintro ⟨hfe, hft⟩
        rw [total_eq] at hft
        let Q : C(Circle, ℂ) →ₗ[ℂ] C(Circle, ℂ) :=
          LinearMap.id - (cL 0 : C(Circle, ℂ) →ₗ[ℂ] ℂ).smulRight (e 0)
        have hQ : ∀ g, Q g = g - c 0 g • e 0 := fun g => rfl
        have hQc : Continuous Q := continuous_id.sub ((cL 0).continuous.smul continuous_const)
        have h1 : f ∈ W.comap ((LinearMap.id + R) ∘ₗ Q) := by
          refine dense_e _ (hW.1.preimage ((continuous_id.add R_cont).comp hQc)) (fun i => ?_) f
          show Q (e i) + R (Q (e i)) ∈ W
          rw [hQ, c_e]
          by_cases hi0 : i = 0
          · rw [if_pos hi0.symm, hi0, one_smul, sub_self, map_zero, add_zero]; exact W.zero_mem
          · rw [if_neg (Ne.symm hi0), zero_smul, sub_zero, R_e]
            rcases Int.even_or_odd i with hi | hi
            · rw [hi.neg_one_zpow, one_smul]
              obtain ⟨b, hb⟩ := hi
              have := hall i hi0 (by push_cast; omega)
              exact W.add_mem this this
            · rw [hi.neg_one_zpow, neg_one_smul, add_neg_cancel]; exact W.zero_mem
        have h2 : Q f + R (Q f) ∈ W := h1
        rw [hQ, hft, zero_smul, sub_zero, hR2 f hfe] at h2
        have := W.smul_mem (2 : ℂ)⁻¹ h2
        rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this
  · intro hodd
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    right
    obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff W).1 hbot
    obtain ⟨k, hk⟩ := exists_coeff hf0
    have hkW := e_mem hW hf hk
    obtain ⟨b, hb⟩ := par_odd (hodd _ hkW)
    have hall := all_same hW 1 (by norm_num) (by norm_num) hkW (by omega) (by push_cast; omega)
    intro f
    refine ⟨hodd f, fun hfo => ?_⟩
    have h1 : f ∈ W.comap (LinearMap.id - R) := by
      refine dense_e _ (hW.1.preimage (continuous_id.sub R_cont)) (fun i => ?_) f
      show e i - R (e i) ∈ W
      rw [R_e]
      rcases Int.even_or_odd i with hi | hi
      · rw [hi.neg_one_zpow, one_smul, sub_self]; exact W.zero_mem
      · rw [hi.neg_one_zpow, neg_one_smul, sub_neg_eq_add]
        obtain ⟨b, hb⟩ := hi
        have := hall i (by omega) (by push_cast; omega)
        exact W.add_mem this this
    have h2 : f - R f ∈ W := h1
    have h3 : f - R f = (2 : ℂ) • f := by
      ext z
      rw [ContinuousMap.sub_apply, R_apply, hfo z, ContinuousMap.smul_apply, smul_eq_mul]; ring
    rw [h3] at h2
    have := W.smul_mem (2 : ℂ)⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this
