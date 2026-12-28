import OMAStatements.S_mo_331213_c2
import Mathlib.Tactic

namespace WC331

open MeasureTheory Set Filter Topology
open scoped Gradient Laplacian

variable {N : ℕ}

theorem integ {Ω K : Set (EuclideanSpace ℝ (Fin N))} {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hF : ContinuousOn F Ω) (h0 : ∀ x, x ∉ K → F x = 0) :
    Integrable F := by
  have h1 : IntegrableOn F K := (hF.mono hKΩ).integrableOn_compact hK
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
  intro x hx
  by_contra h
  exact hx (h0 x h)

theorem setint {Ω K : Set (EuclideanSpace ℝ (Fin N))} {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hKΩ : K ⊆ Ω) (h0 : ∀ x, x ∉ K → F x = 0) : ∫ x in Ω, F x = ∫ x, F x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => h0 x (fun h => hx (hKΩ h)))

theorem fd_zero {φ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∉ tsupport φ) : fderiv ℝ φ =ᶠ[𝓝 x] 0 := by
  have h : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  filter_upwards [(h.fderiv (𝕜 := ℝ))] with y hy
  rw [hy]
  simp

theorem fd_zero1 {φ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∉ tsupport φ) : fderiv ℝ φ x = 0 := by
  simpa using (fd_zero hx).self_of_nhds

theorem fd_zero2 {φ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∉ tsupport φ) : fderiv ℝ (fderiv ℝ φ) x = 0 := by
  rw [(fd_zero hx).fderiv_eq]
  simp

theorem lap_formula (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    Δ φ x = ∑ i, fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.basisFun (Fin N) ℝ i)
      (EuclideanSpace.basisFun (Fin N) ℝ i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin N) ℝ)]
  simp [iteratedFDeriv_two_apply]

theorem lap_zero {φ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∉ tsupport φ) : Δ φ x = 0 := by
  rw [lap_formula, fd_zero2 hx]
  simp

theorem lap_cont {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (fun x => Δ φ x) := by
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have : (fun x => Δ φ x) = fun x => ∑ i, fderiv ℝ (fderiv ℝ φ) x
      (EuclideanSpace.basisFun (Fin N) ℝ i) (EuclideanSpace.basisFun (Fin N) ℝ i) := by
    funext x
    exact lap_formula φ x
  rw [this]
  exact continuous_finsetSum _ (fun i _ =>
    ((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const)

theorem timecont {Ω K : Set (EuclideanSpace ℝ (Fin N))} {S : Set ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hG : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin N) => G z.1 z.2) (S ×ˢ Ω))
    (h0 : ∀ s x, x ∉ K → G s x = 0) :
    ContinuousOn (fun s => ∫ x in Ω, G s x) S := by
  have hrw : (fun s => ∫ x in Ω, G s x) = fun s => ∫ x, G s x := by
    funext s
    exact setint hKΩ (h0 s)
  rw [hrw]
  refine continuousOn_integral_of_compact_support hK ?_ (fun s x _ hx => h0 s x hx)
  intro z hz
  by_cases hx : z.2 ∈ Ω
  · have h1 := hG z ⟨hz.1, hx⟩
    refine h1.mono_of_mem_nhdsWithin ?_
    have hopen : IsOpen {w : ℝ × EuclideanSpace ℝ (Fin N) | w.2 ∈ Ω} :=
      hΩ.preimage continuous_snd
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hx), self_mem_nhdsWithin]
      with w hw hw'
    exact ⟨hw'.1, hw⟩
  · have hxK : z.2 ∉ K := fun h => hx (hKΩ h)
    have hopen : IsOpen {w : ℝ × EuclideanSpace ℝ (Fin N) | w.2 ∈ Kᶜ} :=
      hK.isClosed.isOpen_compl.preimage continuous_snd
    have hev : Function.uncurry G =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hxK] with w hw
      exact h0 w.1 w.2 hw
    exact (continuousAt_const.congr hev.symm).continuousWithinAt

theorem slice {Ω : Set (EuclideanSpace ℝ (Fin N))} (p : ℝ → ℝ)
    (φ v : EuclideanSpace ℝ (Fin N) → ℝ) (hΩ : IsOpen Ω) (hp : ContDiff ℝ 2 p)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω)
    (hvd : DifferentiableOn ℝ v Ω) (hvc : ContinuousOn v Ω)
    (hgc : ContinuousOn (fun x => ∇ v x) Ω) :
    (∫ x in Ω, inner ℝ (∇ v x) (∇ (fun y => φ y * deriv p (v y)) x)) =
      (∫ x in Ω, p (v x) * (-(Δ φ x))) +
        ∫ x in Ω, φ x * deriv (deriv p) (v x) * ‖∇ v x‖ ^ 2 := by
  have hK : IsCompact (tsupport φ) := hc
  have hp_d : Differentiable ℝ p := hp.differentiable (by norm_num)
  have hp1 : ContDiff ℝ 1 (deriv p) := (contDiff_succ_iff_deriv (n := 1)).1 hp |>.2.2
  have hp'_d : Differentiable ℝ (deriv p) := hp1.differentiable one_ne_zero
  have hp'_c : Continuous (deriv p) := hp1.continuous
  have hp''_c : Continuous (deriv (deriv p)) := hp1.continuous_deriv le_rfl
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hφ'c : Continuous (fderiv ℝ φ) := hφ1.continuous
  have hφ'd : Differentiable ℝ (fderiv ℝ φ) := hφ1.differentiable one_ne_zero
  have hvdx : ∀ x ∈ Ω, DifferentiableAt ℝ v x :=
    fun x hx => hvd.differentiableAt (hΩ.mem_nhds hx)
  have hφ0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hA : ∀ x, inner ℝ (∇ v x) (∇ (fun y => φ y * deriv p (v y)) x) =
      deriv p (v x) * fderiv ℝ φ x (∇ v x) + φ x * deriv (deriv p) (v x) * ‖∇ v x‖ ^ 2 := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hxΩ := hsub hx
      have h1 : HasFDerivAt (fun y => deriv p (v y)) (deriv (deriv p) (v x) • fderiv ℝ v x) x :=
        (hp'_d (v x)).hasDerivAt.comp_hasFDerivAt x (hvdx x hxΩ).hasFDerivAt
      have h2 : HasFDerivAt (fun y => φ y * deriv p (v y)) (φ x • deriv (deriv p) (v x) • fderiv ℝ v x + deriv p (v x) • fderiv ℝ φ x) x := (hφd x).hasFDerivAt.mul h1
      have h3 : fderiv ℝ v x (∇ v x) = ‖∇ v x‖ ^ 2 := by
        rw [← inner_gradient_left, real_inner_self_eq_norm_sq]
      rw [inner_gradient_right, h2.fderiv]
      simp [h3]
      ring
    · have h1 : (fun y => φ y * deriv p (v y)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
        simp [hy]
      have h2 : ∇ (fun y => φ y * deriv p (v y)) x = 0 := by
        rw [gradient, h1.fderiv_eq]
        simp
      rw [h2, hφ0 x hx, fd_zero1 hx]
      simp
  have hg' : ∀ i x, fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.basisFun (Fin N) ℝ i)) x
      (EuclideanSpace.basisFun (Fin N) ℝ i) = fderiv ℝ (fderiv ℝ φ) x
      (EuclideanSpace.basisFun (Fin N) ℝ i) (EuclideanSpace.basisFun (Fin N) ℝ i) := by
    intro i x
    have h := (hφ'd x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (EuclideanSpace.basisFun (Fin N) ℝ i) x)
    rw [h.fderiv]
    simp
  have hf' : ∀ i x, fderiv ℝ (fun y => p (v y)) x (EuclideanSpace.basisFun (Fin N) ℝ i) *
      fderiv ℝ φ x (EuclideanSpace.basisFun (Fin N) ℝ i) =
      deriv p (v x) * (fderiv ℝ v x (EuclideanSpace.basisFun (Fin N) ℝ i) *
        fderiv ℝ φ x (EuclideanSpace.basisFun (Fin N) ℝ i)) := by
    intro i x
    by_cases hx : x ∈ tsupport φ
    · have h1 : HasFDerivAt (fun y => p (v y)) (deriv p (v x) • fderiv ℝ v x) x :=
        (hp_d (v x)).hasDerivAt.comp_hasFDerivAt x (hvdx x (hsub hx)).hasFDerivAt
      rw [h1.fderiv]
      simp
      ring
    · rw [fd_zero1 hx]
      simp
  have hvi : ∀ i, ContinuousOn
      (fun x => fderiv ℝ v x (EuclideanSpace.basisFun (Fin N) ℝ i)) Ω := by
    intro i
    have : (fun x => fderiv ℝ v x (EuclideanSpace.basisFun (Fin N) ℝ i)) =
        fun x => inner ℝ (∇ v x) (EuclideanSpace.basisFun (Fin N) ℝ i) := by
      funext x
      rw [inner_gradient_left]
    rw [this]
    exact hgc.inner continuousOn_const
  have I1 : ∀ i, Integrable (fun x => deriv p (v x) *
      (fderiv ℝ v x (EuclideanSpace.basisFun (Fin N) ℝ i) *
        fderiv ℝ φ x (EuclideanSpace.basisFun (Fin N) ℝ i))) := by
    intro i
    refine integ hK hsub ?_ (fun x hx => by rw [fd_zero1 hx]; simp)
    exact (hp'_c.comp_continuousOn hvc).mul
      ((hvi i).mul (hφ'c.clm_apply continuous_const).continuousOn)
  have I2 : ∀ i, Integrable (fun x => p (v x) * fderiv ℝ (fderiv ℝ φ) x
      (EuclideanSpace.basisFun (Fin N) ℝ i) (EuclideanSpace.basisFun (Fin N) ℝ i)) := by
    intro i
    refine integ hK hsub ?_ (fun x hx => by rw [fd_zero2 hx]; simp)
    exact (hp.continuous.comp_continuousOn hvc).mul
      (((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply
        continuous_const).continuousOn
  have I3 : ∀ i, Integrable (fun x => p (v x) *
      fderiv ℝ φ x (EuclideanSpace.basisFun (Fin N) ℝ i)) := by
    intro i
    refine integ hK hsub ?_ (fun x hx => by rw [fd_zero1 hx]; simp)
    exact (hp.continuous.comp_continuousOn hvc).mul
      (hφ'c.clm_apply continuous_const).continuousOn
  have ibp : ∀ i, ∫ x, p (v x) * fderiv ℝ (fderiv ℝ φ) x
      (EuclideanSpace.basisFun (Fin N) ℝ i) (EuclideanSpace.basisFun (Fin N) ℝ i) =
      -∫ x, deriv p (v x) * (fderiv ℝ v x (EuclideanSpace.basisFun (Fin N) ℝ i) *
        fderiv ℝ φ x (EuclideanSpace.basisFun (Fin N) ℝ i)) := by
    intro i
    have a1 : Integrable (fun x => fderiv ℝ (fun y => p (v y)) x
        (EuclideanSpace.basisFun (Fin N) ℝ i) *
        (fun y => fderiv ℝ φ y (EuclideanSpace.basisFun (Fin N) ℝ i)) x) := by
      simpa only [hf'] using I1 i
    have a2 : Integrable (fun x => (fun y => p (v y)) x *
        fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.basisFun (Fin N) ℝ i)) x
        (EuclideanSpace.basisFun (Fin N) ℝ i)) := by
      simpa only [hg'] using I2 i
    have a3 : ∀ x ∈ tsupport (fun y => fderiv ℝ φ y (EuclideanSpace.basisFun (Fin N) ℝ i)),
        DifferentiableAt ℝ (fun y => p (v y)) x := by
      intro x hx
      have hxK : x ∈ tsupport φ := by
        by_contra hxK
        have h0 : (fun y => fderiv ℝ φ y (EuclideanSpace.basisFun (Fin N) ℝ i)) =ᶠ[𝓝 x] 0 := by
          filter_upwards [fd_zero hxK] with y hy
          simp [hy]
        exact (notMem_tsupport_iff_eventuallyEq.2 h0) hx
      exact (hp_d (v x)).comp x (hvdx x (hsub hxK))
    have a4 : ∀ x ∈ tsupport (fun y => p (v y)),
        DifferentiableAt ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.basisFun (Fin N) ℝ i)) x :=
      fun x _ => (hφ'd x).clm_apply (differentiableAt_const _)
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (v := EuclideanSpace.basisFun (Fin N) ℝ i) a1 a2 (I3 i) a3 a4
    simpa only [hg', hf'] using h
  have hB : ∫ x, p (v x) * (-(Δ φ x)) = ∫ x, deriv p (v x) * fderiv ℝ φ x (∇ v x) := by
    have e1 : ∀ x, p (v x) * (-(Δ φ x)) = -∑ i, p (v x) * fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.basisFun (Fin N) ℝ i) (EuclideanSpace.basisFun (Fin N) ℝ i) := by
      intro x
      rw [lap_formula, mul_neg, Finset.mul_sum]
    have e2 : ∀ x, deriv p (v x) * fderiv ℝ φ x (∇ v x) =
        ∑ i, deriv p (v x) * (fderiv ℝ v x (EuclideanSpace.basisFun (Fin N) ℝ i) *
          fderiv ℝ φ x (EuclideanSpace.basisFun (Fin N) ℝ i)) := by
      intro x
      rw [← Finset.mul_sum]
      congr 1
      rw [← inner_gradient_left (f := φ),
        ← (EuclideanSpace.basisFun (Fin N) ℝ).sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_gradient_left, real_inner_comm, inner_gradient_left]
      ring
    simp_rw [e1, e2]
    rw [integral_neg, integral_finsetSum _ (fun i _ => I2 i),
      integral_finsetSum _ (fun i _ => I1 i), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [ibp i, neg_neg]
  have IB' : Integrable (fun x => deriv p (v x) * fderiv ℝ φ x (∇ v x)) :=
    integ hK hsub ((hp'_c.comp_continuousOn hvc).mul (hφ'c.continuousOn.clm_apply hgc))
      (fun x hx => by rw [fd_zero1 hx]; simp)
  have IC : Integrable (fun x => φ x * deriv (deriv p) (v x) * ‖∇ v x‖ ^ 2) :=
    integ hK hsub ((hφ.continuous.continuousOn.mul (hp''_c.comp_continuousOn hvc)).mul
      (hgc.norm.pow 2)) (fun x hx => by rw [hφ0 x hx]; simp)
  have s1 : ∫ x in Ω, inner ℝ (∇ v x) (∇ (fun y => φ y * deriv p (v y)) x) =
      ∫ x, inner ℝ (∇ v x) (∇ (fun y => φ y * deriv p (v y)) x) :=
    setint hsub (fun x hx => by rw [hA, hφ0 x hx, fd_zero1 hx]; simp)
  have s2 : ∫ x in Ω, p (v x) * (-(Δ φ x)) = ∫ x, p (v x) * (-(Δ φ x)) :=
    setint hsub (fun x hx => by rw [lap_zero hx]; simp)
  have s3 : ∫ x in Ω, φ x * deriv (deriv p) (v x) * ‖∇ v x‖ ^ 2 =
      ∫ x, φ x * deriv (deriv p) (v x) * ‖∇ v x‖ ^ 2 :=
    setint hsub (fun x hx => by rw [hφ0 x hx]; simp)
  rw [s1, s2, s3, hB, ← integral_add IB' IC]
  exact integral_congr_ae (Eventually.of_forall hA)

end WC331

open MeasureTheory Set Filter Topology
open scoped Gradient Laplacian

theorem OMA.solution : type_of% @OMA.S_mo_331213_c2.main := by
  intro N Ω δ t p φ u hΩ hδt hp hφ hc hsub hud huc hgc
  have hK : IsCompact (tsupport φ) := hc
  have hp_d : Differentiable ℝ p := hp.differentiable (by norm_num)
  have hp1 : ContDiff ℝ 1 (deriv p) := (contDiff_succ_iff_deriv (n := 1)).1 hp |>.2.2
  have hp''_c : Continuous (deriv (deriv p)) := hp1.continuous_deriv le_rfl
  have hφ0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hsl : ∀ s ∈ Icc δ t, ContinuousOn (u s) Ω ∧ ContinuousOn (fun x => ∇ (u s) x) Ω := by
    intro s hs
    have hm : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) => (s, x)) Ω :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hmaps : MapsTo (fun x : EuclideanSpace ℝ (Fin N) => (s, x)) Ω (Icc δ t ×ˢ Ω) :=
      fun x hx => ⟨hs, hx⟩
    exact ⟨huc.comp hm hmaps, hgc.comp hm hmaps⟩
  have key : ∀ s ∈ Icc δ t,
      (∫ x in Ω, inner ℝ (∇ (u s) x) (∇ (fun y => φ y * deriv p (u s y)) x)) =
        (∫ x in Ω, p (u s x) * (-(Δ φ x))) +
          ∫ x in Ω, φ x * deriv (deriv p) (u s x) * ‖∇ (u s) x‖ ^ 2 :=
    fun s hs => WC331.slice p φ (u s) hΩ hp hφ hc hsub (hud s hs) (hsl s hs).1 (hsl s hs).2
  have cB : ContinuousOn (fun s => ∫ x in Ω, p (u s x) * (-(Δ φ x))) (Icc δ t) := by
    refine WC331.timecont (G := fun s x => p (u s x) * (-(Δ φ x))) hΩ hK hsub ?_
      (fun s x hx => by simp [WC331.lap_zero hx])
    exact (hp.continuous.comp_continuousOn huc).mul
      ((WC331.lap_cont hφ).neg.comp continuous_snd).continuousOn
  have cC : ContinuousOn
      (fun s => ∫ x in Ω, φ x * deriv (deriv p) (u s x) * ‖∇ (u s) x‖ ^ 2) (Icc δ t) := by
    refine WC331.timecont
      (G := fun s x => φ x * deriv (deriv p) (u s x) * ‖∇ (u s) x‖ ^ 2) hΩ hK hsub ?_
      (fun s x hx => by simp [hφ0 x hx])
    exact (((hφ.continuous.comp continuous_snd).continuousOn).mul
      (hp''_c.comp_continuousOn huc)).mul (hgc.norm.pow 2)
  have ident : (∫ s in δ..t, ∫ x in Ω,
      inner ℝ (∇ (u s) x) (∇ (fun y => φ y * deriv p (u s y)) x)) =
      (∫ s in δ..t, ∫ x in Ω, p (u s x) * (-(Δ φ x))) +
        ∫ s in δ..t, ∫ x in Ω, φ x * deriv (deriv p) (u s x) * ‖∇ (u s) x‖ ^ 2 := by
    rw [← intervalIntegral.integral_add (cB.intervalIntegrable_of_Icc hδt)
      (cC.intervalIntegrable_of_Icc hδt)]
    exact intervalIntegral.integral_congr
      (fun s hs => key s (by rwa [uIcc_of_le hδt] at hs))
  refine ⟨ident, fun hconv hφnn => ?_⟩
  rw [ident]
  have hmono : Monotone (deriv p) :=
    monotoneOn_univ.1 (hconv.monotoneOn_deriv (fun x _ => hp_d x))
  have hnn : 0 ≤ ∫ s in δ..t, ∫ x in Ω, φ x * deriv (deriv p) (u s x) * ‖∇ (u s) x‖ ^ 2 :=
    intervalIntegral.integral_nonneg hδt (fun s _ =>
      setIntegral_nonneg hΩ.measurableSet (fun x _ =>
        mul_nonneg (mul_nonneg (hφnn x) hmono.deriv_nonneg) (sq_nonneg _)))
  linarith
