import OMAStatements.S_mo_237823
import Mathlib

theorem OMA.W296_237823_key (f : ℂ → ℂ) (z : ℂ) (hf2 : DifferentiableAt ℂ f (star z)) :
    DifferentiableAt ℂ (fun w => f (star w)) z ↔ deriv f (star z) = 0 := by
  constructor
  · intro hg
    have hfs := hf2.hasFDerivAt.restrictScalars ℝ
    have hc : HasFDerivAt (fun w : ℂ => star w) (Complex.conjCLE.toContinuousLinearMap) z :=
      Complex.conjCLE.hasFDerivAt
    have hcomp := hfs.comp z hc
    have hgs := hg.hasFDerivAt.restrictScalars ℝ
    have heq := hgs.unique hcomp
    have e1 := congrArg (fun L => L (1 : ℂ)) heq
    have e2 := congrArg (fun L => L Complex.I) heq
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at e1 e2
    have hI : (fderiv ℂ (fun w => f (star w)) z) Complex.I
        = Complex.I * (fderiv ℂ (fun w => f (star w)) z) 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    have hI2 : (fderiv ℂ f (star z)) ((starRingEnd ℂ) Complex.I)
        = -Complex.I * (fderiv ℂ f (star z)) 1 := by
      rw [Complex.conj_I, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [show (starRingEnd ℂ) 1 = 1 from map_one _] at e1
    rw [hI, hI2, e1] at e2
    have hd : deriv f (star z) = (fderiv ℂ f (star z)) 1 := rfl
    rw [hd]
    have : (2 * Complex.I) * (fderiv ℂ f (star z)) 1 = 0 := by linear_combination e2
    rcases mul_eq_zero.mp this with h | h
    · exfalso; simp at h
    · exact h
  · intro hd
    have h0 : HasDerivAt f 0 (star z) := by
      have := hf2.hasDerivAt; rwa [hd] at this
    have hg : HasDerivAt (fun w => f (star w)) 0 z := by
      rw [hasDerivAt_iff_isLittleO] at h0 ⊢
      simp only [smul_zero, sub_zero] at h0 ⊢
      have ht : Filter.Tendsto (fun w : ℂ => star w) (nhds z) (nhds (star z)) :=
        continuous_star.tendsto z
      have h1 := h0.comp_tendsto ht
      refine h1.trans_isBigO ?_
      apply Asymptotics.isBigO_of_le
      intro w
      simp only [Function.comp_apply]
      rw [← star_sub, norm_star]
    exact hg.differentiableAt

theorem OMA.solution : type_of% @OMA.S_mo_237823.main := by
  intro f z hf1 hf2 hz1 hz2
  simp only
  refine ⟨?_, ?_⟩
  · rw [star_star]
    field_simp
  · rw [← OMA.W296_237823_key f z hf2]
    constructor
    · intro hF
      have hFz : f z / f (star z) ≠ 0 := div_ne_zero hz1 hz2
      have hev : ∀ᶠ w in nhds z, f w ≠ 0 :=
        hf1.continuousAt.eventually_ne hz1
      have h2 : DifferentiableAt ℂ (fun w => f w / (f w / f (star w))) z := hf1.div hF hFz
      apply h2.congr_of_eventuallyEq
      filter_upwards [hev] with w hw
      by_cases hs : f (star w) = 0
      · rw [hs, div_zero, div_zero]
      · field_simp
    · intro hg
      exact hf1.div hg hz2
