import OMAStatements.S_mo_312310
import Mathlib
-- Credit: @pankajarm

namespace OMA.R63W4b
open Filter Topology

theorem holo (ψ : ℝ → ℝ → ℂ) (hψ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry ψ))
    (hpde : ∀ t x, deriv (fun s => ψ s x) t = Complex.I * deriv (ψ t) x) :
    Differentiable ℂ (fun z : ℂ => ψ z.im z.re) := by
  intro z
  have hd : Differentiable ℝ (Function.uncurry ψ) := hψ.differentiable (by simp)
  set p : ℝ × ℝ := (z.im, z.re)
  set L := fderiv ℝ (Function.uncurry ψ) p
  have hL : HasFDerivAt (Function.uncurry ψ) L p := (hd p).hasFDerivAt
  let e : ℂ →L[ℝ] ℝ × ℝ := Complex.imCLM.prod Complex.reCLM
  have he : HasFDerivAt (fun z : ℂ => (z.im, z.re)) e z := e.hasFDerivAt
  have hF : HasFDerivAt (fun z : ℂ => ψ z.im z.re) (L.comp e) z :=
    HasFDerivAt.comp (g := Function.uncurry ψ) z hL he
  -- partial derivatives
  have h1 : HasDerivAt (fun s => ψ s z.re) (L (1, 0)) z.im := by
    have hc : HasDerivAt (fun s : ℝ => (s, z.re)) ((1 : ℝ), (0 : ℝ)) z.im :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have := hL.comp_hasDerivAt z.im hc
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (ψ z.im) (L (0, 1)) z.re := by
    have hc : HasDerivAt (fun y : ℝ => (z.im, y)) ((0 : ℝ), (1 : ℝ)) z.re :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have := hL.comp_hasDerivAt z.re hc
    simpa [Function.comp_def] using this
  have key : L (1, 0) = Complex.I * L (0, 1) := by
    rw [← h1.deriv, ← h2.deriv]; exact hpde _ _
  set c := L (0, 1)
  have hH : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ = L.comp e := by
    refine ContinuousLinearMap.ext fun h => ?_
    have : e h = h.im • ((1:ℝ), (0:ℝ)) + h.re • ((0:ℝ), (1:ℝ)) := by
      simp [e]
    rw [ContinuousLinearMap.comp_apply, this, map_add, map_smul, map_smul, key]
    apply Complex.ext <;> simp <;> ring
  exact (hasFDerivAt_of_restrictScalars ℝ hF hH).differentiableAt

theorem solve : type_of% @OMA.S_mo_312310.main := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  refine ⟨fun x => ((b x : ℝ) : ℂ), ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp b.contDiff
  · exact b.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  intro ψ hψ h0 hpde
  have hD := holo ψ hψ hpde
  have han : AnalyticOnNhd ℂ (fun z : ℂ => ψ z.im z.re) Set.univ := fun z _ => hD.analyticAt z
  have hzero : ∀ y : ℝ, 2 < y → ψ ((y : ℂ).im) ((y : ℂ).re) = 0 := by
    intro y hy
    show ψ 0 y = 0
    rw [h0]
    have : b y = 0 := b.zero_of_le_dist (by
      show (2:ℝ) ≤ dist y 0
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
    simp [this]
  have hfreq : ∃ᶠ z in 𝓝[≠] (3 : ℂ), (fun z : ℂ => ψ z.im z.re) z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hU
    set δ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
    refine ⟨((3 + δ : ℝ) : ℂ), hsub ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have : ((3 + δ : ℝ) : ℂ) - 3 = ((δ : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      have := min_le_left (ε / 2) (1 / 2); linarith
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have := congrArg Complex.re h
      simp at this; linarith
    · exact hzero _ (by linarith)
  have heq := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ _) hfreq (Set.mem_univ (0 : ℂ))
  simp only [Complex.zero_im, Complex.zero_re, Pi.zero_apply] at heq
  rw [h0] at heq
  have : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  simp [this] at heq

end OMA.R63W4b

theorem OMA.solution : type_of% @OMA.S_mo_312310.main := OMA.R63W4b.solve
