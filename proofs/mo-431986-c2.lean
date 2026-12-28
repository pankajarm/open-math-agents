import OMAStatements.S_mo_431986_c2
import Mathlib

/-!
Proof of mo-431986-c2 (both parts of `main`).  Everything in this file compiles, depends only on
the three standard axioms, and contains no placeholder.  The statement is true as written, no scope slip
(n = 0 vacuous; `1 ≤ d` is needed for part 2 only: for d = 0 a nonzero constant system has every point a
local minimum).

CONTENTS
* `snd_nonneg`      K1: IsLocalMin g θ → 0 ≤ D²g(θ)(w,w)   (1D restriction + `isLocalMax_of_deriv_deriv_neg`).
* `kernel_hessian`  Lemma K, abstract (V complex inner product space that also carries a real inner product
                    structure with the same norm; applied to EuclideanSpace ℂ (Fin n), where the real one is the
                    PiLp instance): at a local min θ of ‖f‖² with f θ ≠ 0, f holomorphic C², there is v ≠ 0 with
                    Df(θ) v = 0, ⟪f θ, Df(θ) w⟫_ℝ = 0 ∀ w, ⟪f θ, D²f(θ)(v,w)⟫_ℝ = 0 ∀ w, and Hess(‖f‖²)(v, ·) = 0.
                    Uses H x w = 2(⟪a, B x w⟫ + ⟪A x, A w⟫), so H(Iv,Iv) = -H(v,v) on ker A; PSD + symmetric
                    gives H(v, ·) = 0.
* `sys_contDiff`, `sys_contDiff_joint`, `sys_add`, `sys_smul`, `sysL`.
* `part1`           PART 1 OF `main`, COMPLETE (Morse ⇒ no local minimum at a critical point with f ≠ 0).
* `BadSet`, `main_of_null`   `main n d` follows from `volume (BadSet n d) = 0`.
* `null_of_charts`, `haarCoeff`, `main_of_charts`   Sard skeleton
                    (`addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`); `volume` on `Coeff n d` is Haar.
* `inner_real_eq_re`, `crit_complex`   real conditions of `BadSet` in complex (Hermitian) form.
* affine slots of row k (uses `1 ≤ d`): `m0`, `mj`, `aff`, `sys_aff`, `Lk`, `linPart`, `sys_decomp`,
  `fderiv_sys_decomp`, `fderiv2_sys_decomp`, `aff_apply_mj`, `aff_apply_m0`, `Lk_add_aff`, `aff_ne_zero`.
* the chart `Phi hd k` (`thetaOf`, `aOf`, `lamOf`, `betaOf`) and step (i) `Phi_eq`:
  `Phi hd k (Lk hd k c + aff hd k θ₀ ((sys c θ₀) k)) = c` at a critical point θ₀ with `(sys c θ₀) k ≠ 0`.
* `main_of_chart_facts`   `main n d` for `1 ≤ d` from two facts `hB`, `hC` about the charts (its hypotheses).
* `aff_diff`, `Phi_diff`   fact `hB` (the chart is real-differentiable where the constant slot is nonzero).

* `aff_hasDerivAt`, `aT`, `lamT`, `betT`, `Phi_at`, `aT_zero`, `chart_sing`   fact `hC` (the derivative of the
  chart kills the vector with `v` in the row-`k` linear slots), proved along the curve t ↦ c' + t • u; then
  `OMA.solution` is `main_of_chart_facts` applied to `Phi_diff` and `chart_sing`.  Sketch of `hC`:
 hC  with c' = Lk hd k c + aff hd k θ₀ α₀ (α₀ = (sys c θ₀) k ≠ 0) and u = aff hd k v 0:
     `fderiv ℝ (Phi hd k) c' u = 0`, given ⟪a, A w⟫_ℂ = 0 ∀ w, A v = 0, ⟪a, B v w⟫_ℂ = 0 ∀ w.
     By `Phi_diff` the left side is the derivative at t = 0 of t ↦ Phi hd k (c' + t • u).  Since aff is additive and
     homogeneous in its arguments, c' + t • u = Lk hd k c + aff hd k (θ₀ + t v) α₀, so by `Lk_add_aff`,
     `aff_apply_mj`, `aff_apply_m0`:  Phi hd k (c' + t • u) = r + aff hd k (λ t) (β t), r = Lk hd k c, with
        a t   = sys r (θ₀ + t v) + (α₀ - (sys r (θ₀ + t v)) k) • e_k
        λ t j = -(conj α₀)⁻¹ * ⟪a t, fderiv ℂ (sys r) (θ₀ + t v) e_j⟫_ℂ
        β t   = α₀ - (sys r (θ₀ + t v)) k - ∑ j, λ t j * (θ₀ j + t * v j).
     With D = fderiv ℂ (sys r) θ₀:  A v = 0 and `fderiv_sys_decomp` give D v = -(linPart hd k c v) • e_k, hence
     a'(0) = D v - (D v) k • e_k = 0;  λ_j'(0) = -(conj α₀)⁻¹ (⟪a'(0), D e_j⟫ + ⟪a, B v e_j⟫) = 0 by
     `fderiv2_sys_decomp` and a 0 = sys c θ₀ (see `ha` in `Phi_eq`);  β'(0) = -(D v) k - ∑ j, λ 0 j * v j
     = linPart hd k c v - ∑ j, c k (mj hd j) * v j = 0  (λ 0 j = c k (mj hd j) is `hlam` in `Phi_eq`).
     (`HasDerivAt.inner ℂ` for real-parameter curves; the curve t ↦ fderiv ℂ (sys r) (θ₀ + t v) e_j is
     differentiated as `hB0` in `kernel_hessian`.)
 One-variable check (n = 1): Φ (θ, α) = (b, λ) = (α - q θ + θ q' θ, - q' θ), singular iff q'' θ = 0.
 No cheaper route was found for part 2: the first-order conditions alone give a set of full dimension
 (critical points with f ≠ 0 exist generically), a "map from a lower-dimensional space" argument needs a
 second-order equation solved for a quadratic coefficient and breaks for d = 1, and a Fubini slicing needs
 the measurability of the bad set.  Part 1 has no shorter route through the minimum modulus principle either:
 ‖F‖² for vector-valued holomorphic F can have nonzero local minima, the Hessian argument is the proof.
-/

open OMA.S_mo_431986_c2

namespace OMAaux431986

/-- K1: second-order necessary condition at a local minimum. -/
theorem snd_nonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (g : X → ℝ)
    (hgd : Differentiable ℝ g) (hg2 : Differentiable ℝ (fderiv ℝ g)) (θ w : X)
    (hmin : IsLocalMin g θ) : 0 ≤ fderiv ℝ (fderiv ℝ g) θ w w := by
  by_contra hneg
  push Not at hneg
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => θ + t • w) w t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const w).const_add θ
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => g (θ + t • w)) (fderiv ℝ g (θ + t • w) w) t := by
    intro t
    exact HasFDerivAt.comp_hasDerivAt (x := t) (hgd (θ + t • w)).hasFDerivAt (hline t)
  have hd1 : deriv (fun t : ℝ => g (θ + t • w)) = fun t => fderiv ℝ g (θ + t • w) w :=
    funext fun t => (h1 t).deriv
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ g (θ + t • w) w)
      (fderiv ℝ (fderiv ℝ g) θ w w) 0 := by
    have h := HasFDerivAt.comp_hasDerivAt (x := (0:ℝ)) (hg2 (θ + (0:ℝ) • w)).hasFDerivAt (hline 0)
    have h3 := h.clm_apply (hasDerivAt_const (0:ℝ) w)
    simpa using h3
  have hφmin : IsLocalMin (fun t : ℝ => g (θ + t • w)) 0 := by
    have hc : ContinuousAt (fun t : ℝ => θ + t • w) 0 := (hline 0).continuousAt
    have hm : IsLocalMin g ((fun t : ℝ => θ + t • w) 0) := by simpa using hmin
    exact IsLocalMin.comp_continuous (f := g) (g := fun t : ℝ => θ + t • w) hm hc
  have hd0 : deriv (fun t : ℝ => g (θ + t • w)) 0 = 0 := hφmin.deriv_eq_zero
  have hd2 : deriv (deriv (fun t : ℝ => g (θ + t • w))) 0 = fderiv ℝ (fderiv ℝ g) θ w w := by
    rw [hd1]; exact h2.deriv
  have hmax : IsLocalMax (fun t : ℝ => g (θ + t • w)) 0 :=
    isLocalMax_of_deriv_deriv_neg (by rw [hd2]; exact hneg) hd0 (h1 0).continuousAt
  have hconst : (fun t : ℝ => g (θ + t • w)) =ᶠ[nhds 0] fun _ => g (θ + (0:ℝ) • w) := by
    filter_upwards [hmax, hφmin] with t ha hb using le_antisymm ha hb
  have h0 : deriv (deriv (fun t : ℝ => g (θ + t • w))) 0
      = deriv (deriv (fun _ : ℝ => g (θ + (0:ℝ) • w))) 0 := hconst.deriv.deriv_eq
  rw [hd2] at h0
  simp at h0
  linarith

/-- Lemma K: at a local minimum `θ` of `‖f‖²` with `f θ ≠ 0` (`f` holomorphic) there is a kernel
vector `v ≠ 0` of `Df(θ)` with `⟪f θ, D²f(θ)(v, w)⟫ = 0` for all `w`, and the real Hessian of `‖f‖²`
vanishes on `v`. -/
theorem kernel_hessian {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [InnerProductSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    (f : V → V) (hf : ContDiff ℂ 2 f) (θ : V) (ha : f θ ≠ 0)
    (hcrit : fderiv ℝ (fun z => ‖f z‖ ^ 2) θ = 0)
    (hmin : IsLocalMin (fun z => ‖f z‖ ^ 2) θ) :
    ∃ v : V, v ≠ 0 ∧ fderiv ℂ f θ v = 0 ∧
      (∀ w, inner ℝ (f θ) (fderiv ℂ f θ w) = 0) ∧
      (∀ w, inner ℝ (f θ) (fderiv ℂ (fderiv ℂ f) θ v w) = 0) ∧
      ∀ w, fderiv ℝ (fderiv ℝ (fun z => ‖f z‖ ^ 2)) θ v w = 0 := by
  set g : V → ℝ := fun z => ‖f z‖ ^ 2 with hg
  have hfd : Differentiable ℂ f := hf.differentiable (by norm_num)
  have hfR : ContDiff ℝ 2 f := hf.restrict_scalars ℝ
  have hgC : ContDiff ℝ 2 g := hfR.norm_sq ℝ
  have hgd : Differentiable ℝ g := hgC.differentiable (by norm_num)
  have hg2 : Differentiable ℝ (fderiv ℝ g) :=
    (hgC.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hf2 : Differentiable ℂ (fderiv ℂ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD1 : ∀ z w, fderiv ℝ g z w = 2 * inner ℝ (f z) (fderiv ℂ f z w) := by
    intro z w
    have h := ((hfd z).hasFDerivAt.restrictScalars ℝ).norm_sq
    rw [show fderiv ℝ g z = _ from h.fderiv]
    simp [two_smul, two_mul]
  set A := fderiv ℂ f θ with hA
  set B := fderiv ℂ (fderiv ℂ f) θ with hB
  have hperp : ∀ w, inner ℝ (f θ) (A w) = 0 := by
    intro w
    have h := hD1 θ w
    rw [hcrit, zero_apply] at h
    linarith
  have hns : ¬ Function.Surjective A := by
    intro hs
    obtain ⟨w, hw⟩ := hs (f θ)
    have h := hperp w
    rw [hw, real_inner_self_eq_norm_sq] at h
    exact ha (by simpa using h)
  have hni : ¬ Function.Injective A := fun hi =>
    hns ((LinearMap.injective_iff_surjective (f := (A : V →ₗ[ℂ] V))).1 hi)
  obtain ⟨v, hv0, hAv⟩ : ∃ v, v ≠ 0 ∧ A v = 0 := by
    by_contra hcon
    push Not at hcon
    exact hni ((injective_iff_map_eq_zero A).2 fun x hx => by
      by_contra hx0
      exact hcon x hx0 hx)
  have hH : ∀ x w, fderiv ℝ (fderiv ℝ g) θ x w
      = 2 * (inner ℝ (f θ) (B x w) + inner ℝ (A x) (A w)) := by
    intro x w
    have e1 : fderiv ℝ (fun z => fderiv ℝ g z w) θ x = fderiv ℝ (fderiv ℝ g) θ x w := by
      have h : HasFDerivAt (fun z => fderiv ℝ g z w)
          ((fderiv ℝ g θ).comp (0 : V →L[ℝ] V) + (fderiv ℝ (fderiv ℝ g) θ).flip w) θ :=
        (hg2 θ).hasFDerivAt.clm_apply (hasFDerivAt_const w θ)
      rw [h.fderiv]; simp
    have hfun : (fun z => fderiv ℝ g z w) = fun z => 2 * inner ℝ (f z) (fderiv ℂ f z w) :=
      funext fun z => hD1 z w
    have hA1 : HasFDerivAt f (A.restrictScalars ℝ) θ := (hfd θ).hasFDerivAt.restrictScalars ℝ
    have hB0 : HasFDerivAt (fun z => fderiv ℂ f z w) (B.flip w) θ := by
      have h := (hf2 θ).hasFDerivAt.clm_apply (hasFDerivAt_const w θ)
      simpa using h
    have hB1 : HasFDerivAt (fun z => fderiv ℂ f z w) ((B.flip w).restrictScalars ℝ) θ :=
      hB0.restrictScalars ℝ
    have h3 := (HasFDerivAt.inner ℝ hA1 hB1).const_mul 2
    rw [← e1, hfun, h3.fderiv]
    simp [fderivInnerCLM_apply]
    rfl
  have hpsd : ∀ w, 0 ≤ fderiv ℝ (fderiv ℝ g) θ w w := fun w => snd_nonneg g hgd hg2 θ w hmin
  have hsymm : ∀ x y, fderiv ℝ (fderiv ℝ g) θ x y = fderiv ℝ (fderiv ℝ g) θ y x :=
    fun x y => (hgC.contDiffAt.isSymmSndFDerivAt (by simp)) x y
  have e1 : A ((Complex.I : ℂ) • v) = 0 := by rw [map_smul, hAv, smul_zero]
  have e2 : B ((Complex.I : ℂ) • v) ((Complex.I : ℂ) • v) = - B v v := by
    simp [smul_smul]
  have hvv : inner ℝ (f θ) (B v v) = 0 := by
    have h1 := hpsd v
    have h2 := hpsd ((Complex.I : ℂ) • v)
    rw [hH, hAv, inner_zero_left, add_zero] at h1
    rw [hH, e1, e2, inner_zero_left, add_zero, inner_neg_right] at h2
    linarith
  have hvv' : fderiv ℝ (fderiv ℝ g) θ v v = 0 := by
    rw [hH, hAv, inner_zero_left, add_zero, hvv, mul_zero]
  have hHv : ∀ w, fderiv ℝ (fderiv ℝ g) θ v w = 0 := by
    intro w
    by_contra hne
    have key : ∀ t : ℝ,
        0 ≤ fderiv ℝ (fderiv ℝ g) θ w w + 2 * t * fderiv ℝ (fderiv ℝ g) θ v w := by
      intro t
      have h := hpsd (w + t • v)
      simp only [map_add, map_smul, add_apply,
        smul_apply, smul_eq_mul] at h
      rw [hsymm w v, hvv'] at h
      linarith
    have h := key (-(fderiv ℝ (fderiv ℝ g) θ w w + 1) / (2 * fderiv ℝ (fderiv ℝ g) θ v w))
    have e : 2 * (-(fderiv ℝ (fderiv ℝ g) θ w w + 1) / (2 * fderiv ℝ (fderiv ℝ g) θ v w))
        * fderiv ℝ (fderiv ℝ g) θ v w = -(fderiv ℝ (fderiv ℝ g) θ w w + 1) := by
      field_simp
    rw [e] at h
    linarith
  refine ⟨v, hv0, hAv, hperp, fun w => ?_, hHv⟩
  have h := hHv w
  rw [hH, hAv, inner_zero_left, add_zero] at h
  linarith

theorem sys_contDiff {n d : ℕ} (c : Coeff n d) : ContDiff ℂ 2 (sys c) := by
  apply contDiff_piLp' (p := 2)
  intro i
  show ContDiff ℂ 2 (fun z : EuclideanSpace ℂ (Fin n) =>
    ∑ m : Mon n d, c i m * ∏ j, z j ^ (m.1 j : ℕ))
  refine ContDiff.sum fun m _ => contDiff_const.mul (contDiff_prod fun j _ => ?_)
  exact (contDiff_piLp_apply (p := 2)).pow _

/-- Part 1 of `main` (complete). -/
theorem part1 {n d : ℕ} (c : Coeff n d) (hM : IsMorse (normSqSys c))
    (θ : EuclideanSpace ℂ (Fin n)) (ha : sys c θ ≠ 0) (hcrit : fderiv ℝ (normSqSys c) θ = 0) :
    ¬ IsLocalMin (normSqSys c) θ := by
  intro hmin
  obtain ⟨v, hv0, -, -, -, hv⟩ := kernel_hessian (sys c) (sys_contDiff c) θ ha hcrit hmin
  exact hv0 (hM θ hcrit v hv)

/-- The set of systems that have a point satisfying the first and second order conditions of
Lemma K.  Part 2 of `main` is reduced below to: this set is Lebesgue-null. -/
def BadSet (n d : ℕ) : Set (Coeff n d) :=
  {c | ∃ θ v : EuclideanSpace ℂ (Fin n), v ≠ 0 ∧ sys c θ ≠ 0 ∧
      (∀ w, inner ℝ (sys c θ) (fderiv ℂ (sys c) θ w) = 0) ∧ fderiv ℂ (sys c) θ v = 0 ∧
      ∀ w, inner ℝ (sys c θ) (fderiv ℂ (fderiv ℂ (sys c)) θ v w) = 0}

/-- `main` follows from the nullity of `BadSet` (the Sard step, still to be proved). -/
theorem main_of_null (n d : ℕ) (hnull : MeasureTheory.volume (BadSet n d) = 0) :
    (∀ c : Coeff n d, IsMorse (normSqSys c) →
      ∀ θ, sys c θ ≠ 0 → fderiv ℝ (normSqSys c) θ = 0 → ¬ IsLocalMin (normSqSys c) θ) ∧
    (∀ᵐ c : Coeff n d ∂MeasureTheory.volume,
      ∀ θ, sys c θ ≠ 0 → fderiv ℝ (normSqSys c) θ = 0 → ¬ IsLocalMin (normSqSys c) θ) := by
  refine ⟨fun c hM θ ha hcrit => part1 c hM θ ha hcrit, ?_⟩
  rw [MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null ?_ hnull
  intro c hc
  simp only [Set.mem_ofPred_eq] at hc
  push Not at hc
  obtain ⟨θ, ha, hcrit, hmin⟩ := hc
  obtain ⟨v, hv0, hAv, h1, h2, -⟩ := kernel_hessian (sys c) (sys_contDiff c) θ ha hcrit hmin
  exact ⟨θ, v, hv0, ha, h1, hAv, h2⟩

/-- Skeleton of the Sard step: a set covered by countably many images `Φ k '' S k`, where `Φ k` is
differentiable on `S k` with a derivative that kills a nonzero vector, is null. -/
theorem null_of_charts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Countable ι] (Φ : ι → E → E) (S : ι → Set E) (T : Set E)
    (hd : ∀ k, ∀ x ∈ S k, DifferentiableAt ℝ (Φ k) x)
    (hs : ∀ k, ∀ x ∈ S k, ∃ u : E, u ≠ 0 ∧ fderiv ℝ (Φ k) x u = 0)
    (hT : T ⊆ ⋃ k, Φ k '' S k) : μ T = 0 := by
  refine MeasureTheory.measure_mono_null hT ((MeasureTheory.measure_iUnion_null_iff).2 fun k => ?_)
  refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (f' := fun x => fderiv ℝ (Φ k) x) (fun x hx => (hd k x hx).hasFDerivAt.hasFDerivWithinAt) ?_
  intro x hx
  obtain ⟨u, hu0, hu⟩ := hs k x hx
  by_contra hdet
  have hinj : Function.Injective (fderiv ℝ (Φ k) x) := by
    have h := (LinearMap.det_eq_zero_iff_ker_ne_bot (f := (fderiv ℝ (Φ k) x : E →ₗ[ℝ] E))).not.1 hdet
    rw [not_not] at h
    exact LinearMap.ker_eq_bot.1 h
  exact hu0 (hinj (by rw [hu, map_zero]))

/-- `volume` on the coefficient space is an additive Haar measure (instance search does not find
this for the nested Pi type). -/
theorem haarCoeff (n d : ℕ) :
    (MeasureTheory.volume : MeasureTheory.Measure (Coeff n d)).IsAddHaarMeasure :=
  MeasureTheory.Measure.pi.isAddHaarMeasure
    (fun _ : Fin n => (MeasureTheory.volume : MeasureTheory.Measure (Mon n d → ℂ)))

/-- `main` (for given `n d`) follows from a countable family of singular charts covering `BadSet`. -/
theorem main_of_charts (n d : ℕ) {ι : Type*} [Countable ι]
    (Φ : ι → Coeff n d → Coeff n d) (S : ι → Set (Coeff n d))
    (hd : ∀ k, ∀ x ∈ S k, DifferentiableAt ℝ (Φ k) x)
    (hs : ∀ k, ∀ x ∈ S k, ∃ u : Coeff n d, u ≠ 0 ∧ fderiv ℝ (Φ k) x u = 0)
    (hT : BadSet n d ⊆ ⋃ k, Φ k '' S k) :
    (∀ c : Coeff n d, IsMorse (normSqSys c) →
      ∀ θ, sys c θ ≠ 0 → fderiv ℝ (normSqSys c) θ = 0 → ¬ IsLocalMin (normSqSys c) θ) ∧
    (∀ᵐ c : Coeff n d ∂MeasureTheory.volume,
      ∀ θ, sys c θ ≠ 0 → fderiv ℝ (normSqSys c) θ = 0 → ¬ IsLocalMin (normSqSys c) θ) := by
  have := haarCoeff n d
  exact main_of_null n d (null_of_charts MeasureTheory.volume Φ S (BadSet n d) hd hs hT)

/-! Small facts that the chart construction will need (compiled). -/

theorem sys_contDiff_joint (n d : ℕ) :
    ContDiff ℂ 2 (fun p : Coeff n d × EuclideanSpace ℂ (Fin n) => sys p.1 p.2) := by
  apply contDiff_piLp' (p := 2)
  intro i
  show ContDiff ℂ 2 (fun p : Coeff n d × EuclideanSpace ℂ (Fin n) =>
    ∑ m : Mon n d, p.1 i m * ∏ j, p.2 j ^ (m.1 j : ℕ))
  refine ContDiff.sum fun m _ => ContDiff.mul ?_ (contDiff_prod fun j _ => ?_)
  · exact (contDiff_apply_apply ℂ ℂ i m).comp contDiff_fst
  · exact ((contDiff_piLp_apply (p := 2)).comp contDiff_snd).pow _

theorem sys_add {n d : ℕ} (c c' : Coeff n d) (z : EuclideanSpace ℂ (Fin n)) :
    sys (c + c') z = sys c z + sys c' z := by
  ext i
  simp [sys, add_mul, Finset.sum_add_distrib]

theorem sys_smul {n d : ℕ} (t : ℂ) (c : Coeff n d) (z : EuclideanSpace ℂ (Fin n)) :
    sys (t • c) z = t • sys c z := by
  ext i
  simp [sys, Finset.mul_sum, mul_assoc]

/-- The real inner product on `EuclideanSpace ℂ (Fin n)` used in `BadSet` is the real part of the
Hermitian one. -/
theorem inner_real_eq_re {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) :
    inner ℝ x y = (inner ℂ x y).re := by
  simp [PiLp.inner_apply, Complex.inner, RCLike.inner_apply, Complex.re_sum, mul_comm]

/-- The real first-order condition of `BadSet` in complex form. -/
theorem crit_complex {n : ℕ} (a : EuclideanSpace ℂ (Fin n))
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (h : ∀ w, inner ℝ a (A w) = 0) : ∀ w, inner ℂ a (A w) = 0 := by
  intro w
  have h1 := h w
  have h2 := h (Complex.I • w)
  rw [inner_real_eq_re] at h1 h2
  rw [map_smul, inner_smul_right] at h2
  apply Complex.ext
  · simpa using h1
  · simpa using h2

/-! Affine slots of row `k` (this is where `1 ≤ d` enters). -/

/-- The constant monomial. -/
def m0 (n d : ℕ) : Mon n d := ⟨fun _ => 0, by simp⟩

/-- The monomial `z_j`. -/
def mj {n d : ℕ} (hd : 1 ≤ d) (j : Fin n) : Mon n d :=
  ⟨fun l => if l = j then ⟨1, by omega⟩ else 0, by
    have h : ∀ l : Fin n, (((if l = j then (⟨1, by omega⟩ : Fin (d + 1)) else 0 : Fin (d + 1)) : ℕ))
        = if l = j then 1 else 0 := by
      intro l; split_ifs <;> simp
    simp only [h]
    simpa using hd⟩

theorem m0_prod {n d : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    ∏ l, z l ^ (((m0 n d).1 l : Fin (d + 1)) : ℕ) = 1 := by
  simp [m0]

theorem mj_prod {n d : ℕ} (hd : 1 ≤ d) (j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    ∏ l, z l ^ (((mj hd j).1 l : Fin (d + 1)) : ℕ) = z j := by
  have h : ∀ l : Fin n, z l ^ (((mj hd j).1 l : Fin (d + 1)) : ℕ) = if l = j then z j else 1 := by
    intro l
    by_cases h : l = j
    · subst h; simp [mj]
    · simp [mj, h]
  simp [h]

theorem sys_single {n d : ℕ} (k : Fin n) (m : Mon n d) (x : ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    sys (Pi.single k (Pi.single m x)) z
      = (x * ∏ j, z j ^ (m.1 j : ℕ)) • EuclideanSpace.single k (1 : ℂ) := by
  ext i
  by_cases h : i = k
  · subst h
    simp [sys, Pi.single_apply]
  · simp [sys, h]

/-- `c ↦ sys c z` as a linear map. -/
noncomputable def sysL {n d : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    Coeff n d →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun c := sys c z
  map_add' c c' := sys_add c c' z
  map_smul' t c := sys_smul t c z

/-- The coefficient vector with `lam j` at `(k, z_j)`, `β` at `(k, 1)` and `0` elsewhere. -/
noncomputable def aff {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (lam : Fin n → ℂ) (β : ℂ) : Coeff n d :=
  Pi.single k (Pi.single (m0 n d) β) + ∑ j, Pi.single k (Pi.single (mj hd j) (lam j))

theorem sys_aff {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (lam : Fin n → ℂ) (β : ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    sys (aff hd k lam β) z = (∑ j, lam j * z j + β) • EuclideanSpace.single k (1 : ℂ) := by
  have h : sys (aff hd k lam β) z = sysL z (aff hd k lam β) := rfl
  rw [h, aff, map_add, map_sum]
  simp only [sysL, LinearMap.coe_mk, AddHom.coe_mk, sys_single, mj_prod, m0_prod]
  rw [mul_one, ← Finset.sum_smul, ← add_smul, add_comm]

/-- Remove the row-`k` affine slots. -/
noncomputable def Lk {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (c : Coeff n d) : Coeff n d :=
  c - aff hd k (fun j => c k (mj hd j)) (c k (m0 n d))

theorem sys_decomp {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (c : Coeff n d)
    (z : EuclideanSpace ℂ (Fin n)) :
    sys c z = sys (Lk hd k c) z
      + (∑ j, c k (mj hd j) * z j + c k (m0 n d)) • EuclideanSpace.single k (1 : ℂ) := by
  rw [← sys_aff hd, ← sys_add, Lk, sub_add_cancel]

/-- The linear form `z ↦ ∑ j, c k z_j * z j`. -/
noncomputable def linPart {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (c : Coeff n d) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := ∑ j, c k (mj hd j) • EuclideanSpace.proj j

theorem linPart_apply {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (c : Coeff n d)
    (z : EuclideanSpace ℂ (Fin n)) : linPart hd k c z = ∑ j, c k (mj hd j) * z j := by
  simp [linPart]

theorem fderiv_sys_decomp {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (c : Coeff n d)
    (θ : EuclideanSpace ℂ (Fin n)) :
    fderiv ℂ (sys c) θ = fderiv ℂ (sys (Lk hd k c)) θ
      + (linPart hd k c).smulRight (EuclideanSpace.single k (1 : ℂ)) := by
  have hfun : sys c = fun z => sys (Lk hd k c) z
      + (linPart hd k c z + c k (m0 n d)) • EuclideanSpace.single k (1 : ℂ) := by
    funext z; rw [linPart_apply]; exact sys_decomp hd k c z
  have h1 : HasFDerivAt (sys (Lk hd k c)) (fderiv ℂ (sys (Lk hd k c)) θ) θ :=
    ((sys_contDiff (Lk hd k c)).differentiable (by norm_num) θ).hasFDerivAt
  have h2 : HasFDerivAt
      (fun z => (linPart hd k c z + c k (m0 n d)) • EuclideanSpace.single k (1 : ℂ))
      ((linPart hd k c).smulRight (EuclideanSpace.single k (1 : ℂ))) θ :=
    (((linPart hd k c).hasFDerivAt).add_const (c k (m0 n d))).smul_const _
  have h3 : HasFDerivAt (sys c) (fderiv ℂ (sys (Lk hd k c)) θ
      + (linPart hd k c).smulRight (EuclideanSpace.single k (1 : ℂ))) θ := by
    rw [hfun]; exact h1.add h2
  exact h3.fderiv

theorem fderiv2_sys_decomp {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (c : Coeff n d)
    (θ : EuclideanSpace ℂ (Fin n)) :
    fderiv ℂ (fderiv ℂ (sys c)) θ = fderiv ℂ (fderiv ℂ (sys (Lk hd k c))) θ := by
  have hfun : fderiv ℂ (sys c) = fun z => fderiv ℂ (sys (Lk hd k c)) z
      + (linPart hd k c).smulRight (EuclideanSpace.single k (1 : ℂ)) :=
    funext fun z => fderiv_sys_decomp hd k c z
  rw [hfun, fderiv_add_const]

theorem mj_ne_m0 {n d : ℕ} (hd : 1 ≤ d) (j : Fin n) : mj hd j ≠ m0 n d := by
  intro h
  have := congrArg (fun m : Mon n d => (m.1 j : ℕ)) h
  simp [mj, m0] at this

theorem mj_inj {n d : ℕ} (hd : 1 ≤ d) {j j' : Fin n} (h : mj hd j = mj hd j') : j = j' := by
  by_contra hne
  have := congrArg (fun m : Mon n d => (m.1 j : ℕ)) h
  simp [mj, hne] at this

theorem aff_apply_mj {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (lam : Fin n → ℂ) (β : ℂ) (j : Fin n) :
    aff hd k lam β k (mj hd j) = lam j := by
  have h1 : ∀ j' : Fin n, (Pi.single (mj hd j') (lam j') : Mon n d → ℂ) (mj hd j)
      = if j' = j then lam j' else 0 := by
    intro j'
    by_cases h : j' = j
    · subst h; simp
    · have h' : mj hd j ≠ mj hd j' := fun h' => h (mj_inj hd h').symm
      simp [h, h']
  simp [aff, Finset.sum_apply, h1, mj_ne_m0 hd j]

theorem aff_apply_m0 {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (lam : Fin n → ℂ) (β : ℂ) :
    aff hd k lam β k (m0 n d) = β := by
  have h1 : ∀ j' : Fin n, (Pi.single (mj hd j') (lam j') : Mon n d → ℂ) (m0 n d) = 0 := by
    intro j'
    simp [(mj_ne_m0 hd j').symm]
  simp [aff, Finset.sum_apply, h1]

/-! The chart `Phi hd k` of the plan and the identity `Phi c' = c` (step (i)). -/

theorem Lk_apply_mj {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (c : Coeff n d) (j : Fin n) :
    Lk hd k c k (mj hd j) = 0 := by
  simp [Lk, aff_apply_mj]

theorem Lk_apply_m0 {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (c : Coeff n d) :
    Lk hd k c k (m0 n d) = 0 := by
  simp [Lk, aff_apply_m0]

theorem Lk_add_aff {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (c : Coeff n d) (lam : Fin n → ℂ) (β : ℂ) :
    Lk hd k (Lk hd k c + aff hd k lam β) = Lk hd k c := by
  have h1 : (fun j => (Lk hd k c + aff hd k lam β) k (mj hd j)) = lam := by
    funext j; simp [Lk_apply_mj, aff_apply_mj]
  have h2 : (Lk hd k c + aff hd k lam β) k (m0 n d) = β := by
    simp [Lk_apply_m0, aff_apply_m0]
  show (Lk hd k c + aff hd k lam β) - aff hd k (fun j => (Lk hd k c + aff hd k lam β) k (mj hd j))
    ((Lk hd k c + aff hd k lam β) k (m0 n d)) = Lk hd k c
  rw [h1, h2, add_sub_cancel_right]

/-- `θ` read from the row-`k` linear slots. -/
noncomputable def thetaOf {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (c : Coeff n d) :
    EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j => c k (mj hd j))

noncomputable def aOf {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (c : Coeff n d) :
    EuclideanSpace ℂ (Fin n) :=
  sys (Lk hd k c) (thetaOf hd k c)
    + (c k (m0 n d) - sys (Lk hd k c) (thetaOf hd k c) k) • EuclideanSpace.single k (1 : ℂ)

noncomputable def lamOf {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (c : Coeff n d) : Fin n → ℂ := fun j =>
  -(starRingEnd ℂ (c k (m0 n d)))⁻¹ * inner ℂ (aOf hd k c)
    (fderiv ℂ (sys (Lk hd k c)) (thetaOf hd k c) (EuclideanSpace.single j (1 : ℂ)))

noncomputable def betaOf {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (c : Coeff n d) : ℂ :=
  c k (m0 n d) - sys (Lk hd k c) (thetaOf hd k c) k - ∑ j, lamOf hd k c j * c k (mj hd j)

/-- The chart of row `k`. -/
noncomputable def Phi {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (c : Coeff n d) : Coeff n d :=
  Lk hd k c + aff hd k (lamOf hd k c) (betaOf hd k c)

/-- Step (i): a system with a critical point `θ₀` of `‖f‖²` at which `(f θ₀) k ≠ 0` is the image
under `Phi hd k` of the point with `θ₀` in the row-`k` linear slots and `(f θ₀) k` in the constant
slot. -/
theorem Phi_eq {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (c : Coeff n d) (θ₀ : EuclideanSpace ℂ (Fin n))
    (hα : sys c θ₀ k ≠ 0)
    (hcrit : ∀ w, inner ℂ (sys c θ₀) (fderiv ℂ (sys c) θ₀ w) = 0) :
    Phi hd k (Lk hd k c + aff hd k (fun j => θ₀ j) (sys c θ₀ k)) = c := by
  set c' := Lk hd k c + aff hd k (fun j => θ₀ j) (sys c θ₀ k) with hc'
  have hL : Lk hd k c' = Lk hd k c := Lk_add_aff hd k c _ _
  have hslots : ∀ j, c' k (mj hd j) = θ₀ j := by
    intro j; simp [hc', Lk_apply_mj, aff_apply_mj]
  have hθ : thetaOf hd k c' = θ₀ := by
    ext j; simp [thetaOf, hslots]
  have hα' : c' k (m0 n d) = sys c θ₀ k := by simp [hc', Lk_apply_m0, aff_apply_m0]
  have hdec := sys_decomp hd k c θ₀
  have hk : sys c θ₀ k = sys (Lk hd k c) θ₀ k + (∑ j, c k (mj hd j) * θ₀ j + c k (m0 n d)) := by
    have := congrArg (fun x : EuclideanSpace ℂ (Fin n) => x k) hdec
    simpa using this
  have ha : aOf hd k c' = sys c θ₀ := by
    rw [aOf, hL, hθ, hα', hk, add_sub_cancel_left]
    exact hdec.symm
  have hne : starRingEnd ℂ (sys c θ₀ k) ≠ 0 := by simpa using hα
  have hlam : lamOf hd k c' = fun j => c k (mj hd j) := by
    funext j
    have h := hcrit (EuclideanSpace.single j (1 : ℂ))
    rw [fderiv_sys_decomp hd k c θ₀] at h
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, inner_add_right,
      inner_smul_right] at h
    have h1 : linPart hd k c (EuclideanSpace.single j (1 : ℂ)) = c k (mj hd j) := by
      simp [linPart_apply]
    have h2 : inner ℂ (sys c θ₀) (EuclideanSpace.single k (1 : ℂ))
        = starRingEnd ℂ (sys c θ₀ k) := by
      simp [EuclideanSpace.inner_single_right]
    rw [h1, h2] at h
    show -(starRingEnd ℂ (c' k (m0 n d)))⁻¹ * inner ℂ (aOf hd k c')
      (fderiv ℂ (sys (Lk hd k c')) (thetaOf hd k c') (EuclideanSpace.single j (1 : ℂ)))
      = c k (mj hd j)
    rw [ha, hL, hθ, hα']
    have h3 : inner ℂ (sys c θ₀)
        (fderiv ℂ (sys (Lk hd k c)) θ₀ (EuclideanSpace.single j (1 : ℂ)))
        = -(c k (mj hd j) * starRingEnd ℂ (sys c θ₀ k)) := by linear_combination h
    rw [h3]; field_simp
  have hbeta : betaOf hd k c' = c k (m0 n d) := by
    show c' k (m0 n d) - sys (Lk hd k c') (thetaOf hd k c') k
      - ∑ j, lamOf hd k c' j * c' k (mj hd j) = c k (m0 n d)
    rw [hL, hθ, hα', hlam, hk]
    simp only [hslots]
    ring
  show Lk hd k c' + aff hd k (lamOf hd k c') (betaOf hd k c') = c
  rw [hL, hlam, hbeta, Lk, sub_add_cancel]

theorem aff_ne_zero {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (v : EuclideanSpace ℂ (Fin n))
    (hv : v ≠ 0) : aff hd k (fun j => v j) 0 ≠ 0 := by
  intro h
  apply hv
  ext j
  have := aff_apply_mj hd k (fun j => v j) 0 j
  rw [h] at this
  simpa using this.symm

/-- `main n d` (for `1 ≤ d`) follows from the two remaining facts about the charts `Phi hd k`:
`hB` (differentiability where the constant slot is nonzero) and `hC` (the derivative kills the
vector with `v` in the row-`k` linear slots, at the point of step (i)). -/
theorem main_of_chart_facts (n d : ℕ) (hd : 1 ≤ d)
    (hB : ∀ (k : Fin n) (c' : Coeff n d), c' k (m0 n d) ≠ 0 → DifferentiableAt ℝ (Phi hd k) c')
    (hC : ∀ (k : Fin n) (c : Coeff n d) (θ₀ v : EuclideanSpace ℂ (Fin n)), sys c θ₀ k ≠ 0 →
        (∀ w, inner ℂ (sys c θ₀) (fderiv ℂ (sys c) θ₀ w) = 0) → fderiv ℂ (sys c) θ₀ v = 0 →
        (∀ w, inner ℂ (sys c θ₀) (fderiv ℂ (fderiv ℂ (sys c)) θ₀ v w) = 0) →
        fderiv ℝ (Phi hd k) (Lk hd k c + aff hd k (fun j => θ₀ j) (sys c θ₀ k))
          (aff hd k (fun j => v j) 0) = 0) :
    (∀ c : Coeff n d, IsMorse (normSqSys c) →
      ∀ θ, sys c θ ≠ 0 → fderiv ℝ (normSqSys c) θ = 0 → ¬ IsLocalMin (normSqSys c) θ) ∧
    (∀ᵐ c : Coeff n d ∂MeasureTheory.volume,
      ∀ θ, sys c θ ≠ 0 → fderiv ℝ (normSqSys c) θ = 0 → ¬ IsLocalMin (normSqSys c) θ) := by
  refine main_of_charts n d (ι := Fin n) (fun k => Phi hd k)
    (fun k => {c' | c' k (m0 n d) ≠ 0 ∧ ∃ u : Coeff n d, u ≠ 0 ∧ fderiv ℝ (Phi hd k) c' u = 0})
    (fun k x hx => hB k x hx.1) (fun k x hx => hx.2) ?_
  intro c hc
  obtain ⟨θ₀, v, hv0, ha, h1, hAv, h2⟩ := hc
  obtain ⟨k, hk⟩ : ∃ k, sys c θ₀ k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact ha (by ext i; simpa using hcon i)
  have h1c := crit_complex (sys c θ₀) (fderiv ℂ (sys c) θ₀) h1
  have h2c := crit_complex (sys c θ₀) (fderiv ℂ (fderiv ℂ (sys c)) θ₀ v) h2
  have hk' : (Lk hd k c + aff hd k (fun j => θ₀ j) (sys c θ₀ k)) k (m0 n d) ≠ 0 := by
    simpa [Lk_apply_m0, aff_apply_m0] using hk
  exact Set.mem_iUnion.2 ⟨k, Lk hd k c + aff hd k (fun j => θ₀ j) (sys c θ₀ k),
    ⟨hk', aff hd k (fun j => v j) 0, aff_ne_zero hd k v hv0, hC k c θ₀ v hk h1c hAv h2c⟩,
    Phi_eq hd k c θ₀ hk h1c⟩

theorem aff_diff {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (lam : X → Fin n → ℂ) (β : X → ℂ) (x : X)
    (hl : ∀ j, DifferentiableAt ℝ (fun y => lam y j) x) (hβ : DifferentiableAt ℝ β x) :
    DifferentiableAt ℝ (fun y => aff hd k (lam y) (β y)) x := by
  rw [differentiableAt_pi]; intro i
  rw [differentiableAt_pi]; intro m
  unfold aff
  simp only [Pi.add_apply, Finset.sum_apply]
  refine DifferentiableAt.add ?_ (DifferentiableAt.fun_sum fun j _ => ?_)
  · by_cases h1 : i = k <;> by_cases h2 : m = m0 n d <;> simp [h1, h2, hβ]
  · by_cases h1 : i = k <;> by_cases h2 : m = mj hd j <;> simp [h1, h2, hl j]

/-- Fact `hB`: the chart is real-differentiable where the constant slot is nonzero. -/
theorem Phi_diff {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (c' : Coeff n d) (hne : c' k (m0 n d) ≠ 0) :
    DifferentiableAt ℝ (Phi hd k) c' := by
  have hco : ∀ m : Mon n d, DifferentiableAt ℝ (fun c : Coeff n d => c k m) c' := fun m => by fun_prop
  have hLk : DifferentiableAt ℝ (Lk hd k) c' :=
    differentiableAt_id.sub (aff_diff hd k _ _ c' (fun j => hco _) (hco _))
  have hθ : DifferentiableAt ℝ (thetaOf hd k) c' := by
    show DifferentiableAt ℝ (fun c : Coeff n d =>
      (WithLp.toLp 2 (fun j => c k (mj hd j)) : EuclideanSpace ℂ (Fin n))) c'
    rw [differentiableAt_piLp]
    intro j
    exact hco _
  have hS : DifferentiableAt ℝ (fun c => sys (Lk hd k c) (thetaOf hd k c)) c' :=
    DifferentiableAt.comp (g := fun p : Coeff n d × EuclideanSpace ℂ (Fin n) => sys p.1 p.2)
      (f := fun c => (Lk hd k c, thetaOf hd k c)) c'
      (((sys_contDiff_joint n d).differentiable (by norm_num)
      (Lk hd k c', thetaOf hd k c')).restrictScalars ℝ) (hLk.prodMk hθ)
  have hSk : DifferentiableAt ℝ (fun c => sys (Lk hd k c) (thetaOf hd k c) k) c' :=
    (differentiableAt_piLp (p := 2)).1 hS k
  have hF : ContDiff ℂ 1 (fun p : Coeff n d × EuclideanSpace ℂ (Fin n) => fderiv ℂ (sys p.1) p.2) :=
    ContDiff.fderiv (f := fun (p : Coeff n d × EuclideanSpace ℂ (Fin n)) z => sys p.1 z)
      (g := fun p => p.2) (m := 2)
      ((sys_contDiff_joint n d).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
      contDiff_snd (by norm_num)
  have hD : ∀ j : Fin n, DifferentiableAt ℝ (fun c => fderiv ℂ (sys (Lk hd k c)) (thetaOf hd k c)
      (EuclideanSpace.single j (1 : ℂ))) c' := by
    intro j
    have h1 : DifferentiableAt ℝ (fun c => fderiv ℂ (sys (Lk hd k c)) (thetaOf hd k c)) c' :=
      DifferentiableAt.comp
        (g := fun p : Coeff n d × EuclideanSpace ℂ (Fin n) => fderiv ℂ (sys p.1) p.2)
        (f := fun c => (Lk hd k c, thetaOf hd k c)) c' ((hF.differentiable (by norm_num)
        (Lk hd k c', thetaOf hd k c')).restrictScalars ℝ) (hLk.prodMk hθ)
    exact (((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin n))
      (EuclideanSpace.single j (1 : ℂ))).restrictScalars ℝ).differentiableAt).comp c' h1
  have ha : DifferentiableAt ℝ (aOf hd k) c' :=
    hS.add (((hco _).sub hSk).smul_const _)
  have hconj : DifferentiableAt ℝ (fun c : Coeff n d => starRingEnd ℂ (c k (m0 n d))) c' :=
    Complex.conjCLE.differentiableAt.comp c' (hco _)
  have hlam : ∀ j, DifferentiableAt ℝ (fun c => lamOf hd k c j) c' := fun j =>
    ((hconj.inv (by simpa using hne)).neg).mul (ha.inner ℂ (hD j))
  have hbeta : DifferentiableAt ℝ (betaOf hd k) c' :=
    ((hco _).sub hSk).sub (DifferentiableAt.fun_sum fun j _ => (hlam j).mul (hco _))
  exact hLk.add (aff_diff hd k _ _ c' hlam hbeta)


/-! Fact `hC`: the derivative of the chart kills the vector with `v` in the row-`k` linear slots. -/

theorem aff_hasDerivAt {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (lam : ℝ → Fin n → ℂ) (β : ℝ → ℂ)
    (lam' : Fin n → ℂ) (β' : ℂ) (x : ℝ)
    (hl : ∀ j, HasDerivAt (fun y => lam y j) (lam' j) x) (hβ : HasDerivAt β β' x) :
    HasDerivAt (fun y => aff hd k (lam y) (β y)) (aff hd k lam' β') x := by
  rw [hasDerivAt_pi]; intro i
  rw [hasDerivAt_pi]; intro m
  unfold aff
  simp only [Pi.add_apply, Finset.sum_apply]
  refine HasDerivAt.add ?_ (HasDerivAt.fun_sum fun j _ => ?_)
  · by_cases h1 : i = k
    · subst h1
      by_cases h2 : m = m0 n d
      · subst h2; simpa using hβ
      · simpa [h2] using hasDerivAt_const x (0:ℂ)
    · simpa [h1] using hasDerivAt_const x (0:ℂ)
  · by_cases h1 : i = k
    · subst h1
      by_cases h2 : m = mj hd j
      · subst h2; simpa using hl j
      · simpa [h2] using hasDerivAt_const x (0:ℂ)
    · simpa [h1] using hasDerivAt_const x (0:ℂ)

theorem aff_zero {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) :
    aff (n := n) (d := d) hd k (fun _ => 0) 0 = 0 := by
  simp [aff]

noncomputable def aT {n d : ℕ} (k : Fin n) (r : Coeff n d) (α : ℂ)
    (ζ : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  sys r ζ + (α - sys r ζ k) • EuclideanSpace.single k (1 : ℂ)

noncomputable def lamT {n d : ℕ} (k : Fin n) (r : Coeff n d) (α : ℂ)
    (ζ : EuclideanSpace ℂ (Fin n)) : Fin n → ℂ := fun j =>
  -(starRingEnd ℂ α)⁻¹ * inner ℂ (aT k r α ζ)
    (fderiv ℂ (sys r) ζ (EuclideanSpace.single j (1 : ℂ)))

noncomputable def betT {n d : ℕ} (k : Fin n) (r : Coeff n d) (α : ℂ)
    (ζ : EuclideanSpace ℂ (Fin n)) : ℂ :=
  α - sys r ζ k - ∑ j, lamT k r α ζ j * ζ j

theorem Phi_at {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (c : Coeff n d)
    (ζ : EuclideanSpace ℂ (Fin n)) (α : ℂ) :
    Phi hd k (Lk hd k c + aff hd k (fun j => ζ j) α) =
      Lk hd k c + aff hd k (lamT k (Lk hd k c) α ζ) (betT k (Lk hd k c) α ζ) := by
  set X := Lk hd k c + aff hd k (fun j => ζ j) α with hX
  have hL : Lk hd k X = Lk hd k c := Lk_add_aff hd k c _ _
  have hslots : ∀ j, X k (mj hd j) = ζ j := by
    intro j; simp [hX, Lk_apply_mj, aff_apply_mj]
  have hθ : thetaOf hd k X = ζ := by
    ext j; simp [thetaOf, hslots]
  have hα' : X k (m0 n d) = α := by simp [hX, Lk_apply_m0, aff_apply_m0]
  have ha : aOf hd k X = aT k (Lk hd k c) α ζ := by
    unfold aOf aT; rw [hL, hθ, hα']
  have hlam : lamOf hd k X = lamT k (Lk hd k c) α ζ := by
    funext j
    show -(starRingEnd ℂ (X k (m0 n d)))⁻¹ * inner ℂ (aOf hd k X)
      (fderiv ℂ (sys (Lk hd k X)) (thetaOf hd k X) (EuclideanSpace.single j (1 : ℂ)))
      = -(starRingEnd ℂ α)⁻¹ * inner ℂ (aT k (Lk hd k c) α ζ)
        (fderiv ℂ (sys (Lk hd k c)) ζ (EuclideanSpace.single j (1 : ℂ)))
    rw [ha, hL, hθ, hα']
  have hbeta : betaOf hd k X = betT k (Lk hd k c) α ζ := by
    show X k (m0 n d) - sys (Lk hd k X) (thetaOf hd k X) k - ∑ j, lamOf hd k X j * X k (mj hd j)
      = α - sys (Lk hd k c) ζ k - ∑ j, lamT k (Lk hd k c) α ζ j * ζ j
    rw [hL, hθ, hα', hlam]
    simp only [hslots]
  show Lk hd k X + aff hd k (lamOf hd k X) (betaOf hd k X) = _
  rw [hL, hlam, hbeta]

theorem aT_zero {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (c : Coeff n d)
    (θ₀ : EuclideanSpace ℂ (Fin n)) : aT k (Lk hd k c) (sys c θ₀ k) θ₀ = sys c θ₀ := by
  have hdec := sys_decomp hd k c θ₀
  have hk : sys c θ₀ k = sys (Lk hd k c) θ₀ k + (∑ j, c k (mj hd j) * θ₀ j + c k (m0 n d)) := by
    have := congrArg (fun x : EuclideanSpace ℂ (Fin n) => x k) hdec
    simpa using this
  unfold aT
  rw [hk, add_sub_cancel_left]
  exact hdec.symm

theorem chart_sing {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (c : Coeff n d)
    (θ₀ v : EuclideanSpace ℂ (Fin n)) (hα : sys c θ₀ k ≠ 0)
    (hcrit : ∀ w, inner ℂ (sys c θ₀) (fderiv ℂ (sys c) θ₀ w) = 0)
    (hAv : fderiv ℂ (sys c) θ₀ v = 0)
    (h2 : ∀ w, inner ℂ (sys c θ₀) (fderiv ℂ (fderiv ℂ (sys c)) θ₀ v w) = 0) :
    fderiv ℝ (Phi hd k) (Lk hd k c + aff hd k (fun j => θ₀ j) (sys c θ₀ k))
      (aff hd k (fun j => v j) 0) = 0 := by
  have hz0 : θ₀ + (0:ℝ) • v = θ₀ := by simp
  have hz : HasDerivAt (fun t : ℝ => θ₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add θ₀
  have hzj : ∀ j, HasDerivAt (fun t : ℝ => (θ₀ + t • v) j) (v j) 0 := fun j =>
    ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt (x := (0:ℝ)) hz
  have hγ : HasDerivAt (fun t : ℝ => Lk hd k c + aff hd k (fun j => (θ₀ + t • v) j) (sys c θ₀ k))
      (aff hd k (fun j => v j) 0) 0 :=
    (aff_hasDerivAt hd k (fun t j => (θ₀ + t • v) j) (fun _ => sys c θ₀ k) (fun j => v j) 0 0 hzj
      (hasDerivAt_const 0 _)).const_add (Lk hd k c)
  have hne : (Lk hd k c + aff hd k (fun j => θ₀ j) (sys c θ₀ k)) k (m0 n d) ≠ 0 := by
    simpa [Lk_apply_m0, aff_apply_m0] using hα
  have hΦd : HasFDerivAt (Phi hd k)
      (fderiv ℝ (Phi hd k) (Lk hd k c + aff hd k (fun j => θ₀ j) (sys c θ₀ k)))
      (Lk hd k c + aff hd k (fun j => (θ₀ + (0:ℝ) • v) j) (sys c θ₀ k)) := by
    rw [hz0]; exact (Phi_diff hd k _ hne).hasFDerivAt
  have hΦ : HasDerivAt
      (fun t : ℝ => Phi hd k (Lk hd k c + aff hd k (fun j => (θ₀ + t • v) j) (sys c θ₀ k)))
      (fderiv ℝ (Phi hd k) (Lk hd k c + aff hd k (fun j => θ₀ j) (sys c θ₀ k))
        (aff hd k (fun j => v j) 0)) 0 := by
    have h := HasFDerivAt.comp_hasDerivAt (x := (0:ℝ)) hΦd hγ
    exact h
  have hSd : HasFDerivAt (sys (Lk hd k c)) ((fderiv ℂ (sys (Lk hd k c)) θ₀).restrictScalars ℝ)
      (θ₀ + (0:ℝ) • v) := by
    rw [hz0]
    exact (((sys_contDiff (Lk hd k c)).differentiable (by norm_num) θ₀).hasFDerivAt).restrictScalars ℝ
  have hS : HasDerivAt (fun t : ℝ => sys (Lk hd k c) (θ₀ + t • v))
      (fderiv ℂ (sys (Lk hd k c)) θ₀ v) 0 := by
    have h := HasFDerivAt.comp_hasDerivAt (x := (0:ℝ)) hSd hz
    exact h
  have hSk : HasDerivAt (fun t : ℝ => sys (Lk hd k c) (θ₀ + t • v) k)
      (fderiv ℂ (sys (Lk hd k c)) θ₀ v k) 0 :=
    ((EuclideanSpace.proj k : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt (x := (0:ℝ)) hS
  have hDv : fderiv ℂ (sys (Lk hd k c)) θ₀ v
      = -(linPart hd k c v • EuclideanSpace.single k (1 : ℂ)) := by
    have h := hAv
    rw [fderiv_sys_decomp hd k c θ₀] at h
    simp only [add_apply, ContinuousLinearMap.smulRight_apply] at h
    exact eq_neg_of_add_eq_zero_left h
  have hDvk : fderiv ℂ (sys (Lk hd k c)) θ₀ v k = -(linPart hd k c v) := by
    rw [hDv]; simp
  have ha : HasDerivAt (fun t : ℝ => aT k (Lk hd k c) (sys c θ₀ k) (θ₀ + t • v)) 0 0 := by
    have h := hS.add (((hasDerivAt_const (0:ℝ) (sys c θ₀ k)).sub hSk).smul_const
      (EuclideanSpace.single k (1 : ℂ)))
    refine HasDerivAt.congr_deriv h ?_
    rw [hDvk, hDv]; simp
  have hf2 : Differentiable ℂ (fderiv ℂ (sys (Lk hd k c))) :=
    ((sys_contDiff (Lk hd k c)).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hE : ∀ j : Fin n, HasDerivAt
      (fun t : ℝ => fderiv ℂ (sys (Lk hd k c)) (θ₀ + t • v) (EuclideanSpace.single j (1 : ℂ)))
      (fderiv ℂ (fderiv ℂ (sys (Lk hd k c))) θ₀ v (EuclideanSpace.single j (1 : ℂ))) 0 := by
    intro j
    have hB0 : HasFDerivAt
        (fun z => fderiv ℂ (sys (Lk hd k c)) z (EuclideanSpace.single j (1 : ℂ)))
        ((fderiv ℂ (fderiv ℂ (sys (Lk hd k c))) θ₀).flip (EuclideanSpace.single j (1 : ℂ))) θ₀ := by
      have h := (hf2 θ₀).hasFDerivAt.clm_apply
        (hasFDerivAt_const (EuclideanSpace.single j (1 : ℂ)) θ₀)
      simpa using h
    have hB1 : HasFDerivAt
        (fun z => fderiv ℂ (sys (Lk hd k c)) z (EuclideanSpace.single j (1 : ℂ)))
        (((fderiv ℂ (fderiv ℂ (sys (Lk hd k c))) θ₀).flip
          (EuclideanSpace.single j (1 : ℂ))).restrictScalars ℝ) (θ₀ + (0:ℝ) • v) := by
      rw [hz0]; exact hB0.restrictScalars ℝ
    have h := HasFDerivAt.comp_hasDerivAt (x := (0:ℝ)) hB1 hz
    exact h
  have hlam : ∀ j : Fin n,
      HasDerivAt (fun t : ℝ => lamT k (Lk hd k c) (sys c θ₀ k) (θ₀ + t • v) j) 0 0 := by
    intro j
    have h := ((HasDerivAt.inner ℂ ha (hE j)).const_mul (-(starRingEnd ℂ (sys c θ₀ k))⁻¹))
    refine HasDerivAt.congr_deriv h ?_
    rw [hz0, aT_zero hd, ← fderiv2_sys_decomp hd k c θ₀, h2, inner_zero_left, add_zero, mul_zero]
  have hlam0 : ∀ j : Fin n, lamT k (Lk hd k c) (sys c θ₀ k) θ₀ j = c k (mj hd j) := by
    intro j
    show -(starRingEnd ℂ (sys c θ₀ k))⁻¹ * inner ℂ (aT k (Lk hd k c) (sys c θ₀ k) θ₀)
      (fderiv ℂ (sys (Lk hd k c)) θ₀ (EuclideanSpace.single j (1 : ℂ))) = c k (mj hd j)
    rw [aT_zero hd]
    have h := hcrit (EuclideanSpace.single j (1 : ℂ))
    rw [fderiv_sys_decomp hd k c θ₀] at h
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, inner_add_right,
      inner_smul_right] at h
    have h1 : linPart hd k c (EuclideanSpace.single j (1 : ℂ)) = c k (mj hd j) := by
      simp [linPart_apply]
    have h2' : inner ℂ (sys c θ₀) (EuclideanSpace.single k (1 : ℂ))
        = starRingEnd ℂ (sys c θ₀ k) := by
      simp [EuclideanSpace.inner_single_right]
    rw [h1, h2'] at h
    have hne' : starRingEnd ℂ (sys c θ₀ k) ≠ 0 := by simpa using hα
    have h3 : inner ℂ (sys c θ₀)
        (fderiv ℂ (sys (Lk hd k c)) θ₀ (EuclideanSpace.single j (1 : ℂ)))
        = -(c k (mj hd j) * starRingEnd ℂ (sys c θ₀ k)) := by linear_combination h
    rw [h3]; field_simp
  have hbet : HasDerivAt (fun t : ℝ => betT k (Lk hd k c) (sys c θ₀ k) (θ₀ + t • v)) 0 0 := by
    have h := ((hasDerivAt_const (0:ℝ) (sys c θ₀ k)).sub hSk).sub
      (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hlam j).mul (hzj j))
    refine HasDerivAt.congr_deriv h ?_
    rw [hz0, hDvk, linPart_apply]
    simp only [hlam0]
    simp
  have hΦ0 : HasDerivAt
      (fun t : ℝ => Phi hd k (Lk hd k c + aff hd k (fun j => (θ₀ + t • v) j) (sys c θ₀ k)))
      0 0 := by
    have hfun : (fun t : ℝ =>
        Phi hd k (Lk hd k c + aff hd k (fun j => (θ₀ + t • v) j) (sys c θ₀ k)))
        = fun t : ℝ => Lk hd k c + aff hd k (lamT k (Lk hd k c) (sys c θ₀ k) (θ₀ + t • v))
            (betT k (Lk hd k c) (sys c θ₀ k) (θ₀ + t • v)) :=
      funext fun t => Phi_at hd k c (θ₀ + t • v) (sys c θ₀ k)
    rw [hfun]
    have h := (aff_hasDerivAt hd k (fun t => lamT k (Lk hd k c) (sys c θ₀ k) (θ₀ + t • v))
      (fun t => betT k (Lk hd k c) (sys c θ₀ k) (θ₀ + t • v)) (fun _ => 0) 0 0 hlam
      hbet).const_add (Lk hd k c)
    exact h.congr_deriv (aff_zero hd k)
  exact hΦ.unique hΦ0

end OMAaux431986

theorem OMA.solution : type_of% @OMA.S_mo_431986_c2.main := fun n d hd =>
  OMAaux431986.main_of_chart_facts n d hd (OMAaux431986.Phi_diff hd)
    (fun k c θ₀ v hα h1 hAv h2 => OMAaux431986.chart_sing hd k c θ₀ v hα h1 hAv h2)
