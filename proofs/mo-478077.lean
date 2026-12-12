import OMAStatements.S_mo_478077
import Mathlib
-- Credit: @pankajarm

open Filter Topology
open scoped ContDiff

namespace OMA.X478077

theorem key {J : Type} [TopologicalSpace J] (p : J → ℂ) (q : ℂ × ℂ → J)
    (c : ℂ × ℂ → OpenPartialHomeomorph J (ℂ × ℂ))
    (hq : Continuous q)
    (hpq : ∀ x, p (q x) = x.1)
    (hsrc : ∀ x, q x ∈ (c x).source)
    (hc1 : ∀ x y, y ∈ (c x).source → (c x y).1 = p y)
    (han : ∀ x, AnalyticAt ℂ (c x ∘ q) x)
    (hb : ∀ x, ∃ b : ℂ → ℂ, AnalyticAt ℂ b (c x (q x)).2 ∧
        ∀ᶠ z in 𝓝 x.2, b (c x (q (x.1, z))).2 = z)
    (x : ℂ × ℂ) :
    Function.Bijective (fderiv ℂ (c x ∘ q) x) ∧
        ∃ g : J → ℂ × ℂ, AnalyticAt ℂ (g ∘ (c x).symm) (c x (q x)) ∧
          (∀ᶠ w in 𝓝 x, g (q w) = w) ∧
          (∀ᶠ y in 𝓝 (q x), q (g y) = y) := by
  set φ : ℂ × ℂ → ℂ × ℂ := c x ∘ q with hφdef
  have hφ : AnalyticAt ℂ φ x := han x
  have hev : ∀ᶠ w in 𝓝 x, q w ∈ (c x).source :=
    hq.continuousAt.preimage_mem_nhds ((c x).open_source.mem_nhds (hsrc x))
  have hfst : (fun w : ℂ × ℂ => (φ w).1) =ᶠ[𝓝 x] (fun w => w.1) := hev.mono fun w hw => by
    simp only [φ, Function.comp]
    rw [hc1 x _ hw, hpq]
  set L := fderiv ℂ φ x with hLdef
  have hL : HasFDerivAt φ L x := hφ.differentiableAt.hasFDerivAt
  have hL1 : ∀ v, (L v).1 = v.1 := by
    have h1 : HasFDerivAt (fun w => (φ w).1) ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp L) x :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp x hL
    have h2 : HasFDerivAt (fun w : ℂ × ℂ => (φ w).1) (ContinuousLinearMap.fst ℂ ℂ ℂ) x :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.congr_of_eventuallyEq hfst
    have := h1.unique h2
    intro v
    exact congrArg (fun T : ℂ × ℂ →L[ℂ] ℂ => T v) this
  obtain ⟨b, hban, hbz⟩ := hb x
  have hi : HasDerivAt (fun z : ℂ => (x.1, z)) ((0 : ℂ), (1 : ℂ)) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
  have h2L : HasFDerivAt (fun w => (φ w).2) ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp L) x :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp x hL
  have hk : HasDerivAt (fun z : ℂ => (φ (x.1, z)).2) (L ((0 : ℂ), (1 : ℂ))).2 x.2 := by
    have := HasFDerivAt.comp_hasDerivAt (x := x.2) (l := fun w => (φ w).2) h2L hi
    exact this
  have hbd : HasDerivAt b (deriv b (c x (q x)).2) (φ (x.1, x.2)).2 :=
    hban.differentiableAt.hasDerivAt
  have hbk : HasDerivAt (fun z : ℂ => b (φ (x.1, z)).2)
      (deriv b (c x (q x)).2 * (L ((0 : ℂ), (1 : ℂ))).2) x.2 := hbd.comp x.2 hk
  have hid : HasDerivAt (fun z : ℂ => b (φ (x.1, z)).2) 1 x.2 :=
    (hasDerivAt_id x.2).congr_of_eventuallyEq (hbz.mono fun z hz => hz)
  have hone := hbk.unique hid
  have hk0 : (L ((0 : ℂ), (1 : ℂ))).2 ≠ 0 := by
    intro h; rw [h, mul_zero] at hone; exact zero_ne_one hone
  have hinj : Function.Injective (L : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : L v = 0 := hv
    have e1 : v.1 = 0 := by rw [← hL1 v, hv']; rfl
    have hvv : v = v.2 • ((0 : ℂ), (1 : ℂ)) := by
      ext
      · simp [e1]
      · simp
    have e2 : v.2 * (L ((0 : ℂ), (1 : ℂ))).2 = 0 := by
      have := congrArg Prod.snd hv'
      rw [hvv, L.map_smul] at this
      simpa using this
    have e3 : v.2 = 0 := by
      rcases mul_eq_zero.mp e2 with h | h
      · exact h
      · exact absurd h hk0
    ext
    · exact e1
    · exact e3
  have hbij : Function.Bijective (L : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨hbij, ?_⟩
  let E : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    (LinearEquiv.ofBijective (L : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) hbij).toContinuousLinearEquiv
  have hE : (E : ℂ × ℂ →L[ℂ] ℂ × ℂ) = L := ContinuousLinearMap.ext fun v => rfl
  have hfE : HasFDerivAt φ (E : ℂ × ℂ →L[ℂ] ℂ × ℂ) x := by rw [hE]; exact hL
  have hs : HasStrictFDerivAt φ (E : ℂ × ℂ →L[ℂ] ℂ × ℂ) x := by
    rw [hE]; exact hφ.hasStrictFDerivAt
  set ψ := hs.localInverse φ E x with hψ
  have hψc : ContDiffAt ℂ ω ψ (φ x) :=
    (hφ.contDiffAt (n := ω)).to_localInverse hfE (by simp)
  have hψa : AnalyticAt ℂ ψ (φ x) := by
    have := contDiffWithinAt_omega_iff_analyticWithinAt.mp (contDiffWithinAt_univ.mpr hψc)
    exact analyticWithinAt_univ.mp this
  refine ⟨fun y => ψ (c x y), ?_, ?_, ?_⟩
  · refine hψa.congr ?_
    have ht : (c x).target ∈ 𝓝 (φ x) := (c x).open_target.mem_nhds ((c x).map_source (hsrc x))
    filter_upwards [ht] with y hy
    simp only [Function.comp]
    rw [(c x).right_inv hy]
  · filter_upwards [hs.eventually_left_inverse] with w hw
    exact hw
  · have hy1 : ∀ᶠ y in 𝓝 (q x), y ∈ (c x).source := (c x).open_source.mem_nhds (hsrc x)
    have hcx : Tendsto (c x) (𝓝 (q x)) (𝓝 (φ x)) := (c x).continuousAt (hsrc x)
    have hy2 : ∀ᶠ y in 𝓝 (q x), φ (ψ (c x y)) = c x y := hcx.eventually hs.eventually_right_inverse
    have htq : Tendsto (fun y => q (ψ (c x y))) (𝓝 (q x)) (𝓝 (q x)) := by
      have h1 : Tendsto ψ (𝓝 (φ x)) (𝓝 x) := hs.localInverse_tendsto
      exact (hq.continuousAt.tendsto.comp h1).comp hcx
    have hy3 : ∀ᶠ y in 𝓝 (q x), q (ψ (c x y)) ∈ (c x).source :=
      htq.eventually ((c x).open_source.mem_nhds (hsrc x))
    filter_upwards [hy1, hy2, hy3] with y h1 h2 h3
    exact (c x).injOn h3 h1 h2

end OMA.X478077

theorem OMA.solution : type_of% @OMA.S_mo_478077.main := by
  intro J _ p q c hq hpq hsrc hc1 han hb x
  exact OMA.X478077.key p q c hq hpq hsrc hc1 han hb x
