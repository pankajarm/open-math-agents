import OMAStatements.S_mo_346936
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace OMA.S_mo_346936

open MeasureTheory Filter Set
open scoped Topology Manifold ContDiff Real

private lemma continuousOn_union_of_closed {P : Type} [TopologicalSpace P]
    {D E : Set P} (hD : IsClosed D) (hE : IsClosed E) (hDE : D ∪ E = univ)
    {w : P → ℝ} (hwD : ContinuousOn w D) (hwE : ContinuousOn w E) :
    ContinuousOn w (D ∪ E) := by
  rw [hDE, continuousOn_univ, continuous_iff_isClosed]
  intro S hS
  have h1 : IsClosed (w ⁻¹' S ∩ D) := by
    rcases continuousOn_iff_isClosed.mp hwD S hS with ⟨T, hT, hEq⟩
    rw [hEq]
    exact hT.inter hD
  have h2 : IsClosed (w ⁻¹' S ∩ E) := by
    rcases continuousOn_iff_isClosed.mp hwE S hS with ⟨T, hT, hEq⟩
    rw [hEq]
    exact hT.inter hE
  have hEq : w ⁻¹' S = (w ⁻¹' S ∩ D) ∪ (w ⁻¹' S ∩ E) := by
    rw [← inter_union_distrib_left, hDE, inter_univ]
  rw [hEq]
  exact h1.union h2

private lemma traceComposition_proof (n : ℕ) : TraceComposition n := by
  intro H _ I P _ _ _ X Y Z _ _ _ _ _ _ μ D E L R s m t hD hE hDE hμ hs hm ht f g
  constructor
  · rintro ⟨w, hwC, hwL, hwR, hwm, hws, hwt⟩
    refine ⟨⟨w ∘ m, hwm⟩, ⟨w, hwC.mono subset_union_left, hwL, hws, rfl⟩,
      ⟨w, hwC.mono subset_union_right, hwR, rfl, hwt⟩⟩
  · rintro ⟨b, ⟨u, huC, huL, hus, hum⟩, ⟨v, hvC, hvR, hvm, hvt⟩⟩
    classical
    let w : P → ℝ := fun p => if p ∈ D then u p else v p
    have huv_inter : ∀ p ∈ D ∩ E, u p = v p := by
      intro p hp
      rw [← hm] at hp
      rcases hp with ⟨y, rfl⟩
      have h1 : u (m y) = b.val y := congrFun hum y
      have h2 : v (m y) = b.val y := congrFun hvm y
      exact h1.trans h2.symm
    have hw_on_D : ∀ p ∈ D, w p = u p := fun p hp => if_pos hp
    have hw_on_E : ∀ p ∈ E, w p = v p := by
      intro p hp
      by_cases hpd : p ∈ D
      · rw [hw_on_D p hpd, huv_inter p ⟨hpd, hp⟩]
      · exact if_neg hpd
    have hwCD : ContinuousOn w D := huC.congr hw_on_D
    have hwCE : ContinuousOn w E := hvC.congr hw_on_E
    have hwC : ContinuousOn w (D ∪ E) := continuousOn_union_of_closed hD hE hDE hwCD hwCE
    have hnot_inter : ∀ᵐ p ∂μ, p ∉ D ∩ E := by
      rw [ae_iff]
      simpa using hμ
    have hwL : Satisfies I μ D L w := by
      filter_upwards [huL, hnot_inter] with p hpU hpNI hpD
      have hpE : p ∉ E := fun h => hpNI ⟨hpD, h⟩
      have hev : w =ᶠ[𝓝 p] u := by
        filter_upwards [hE.isOpen_compl.mem_nhds hpE] with q hq
        have hqD : q ∈ D := by
          have : q ∈ D ∪ E := by rw [hDE]; trivial
          exact this.resolve_right hq
        exact hw_on_D q hqD
      rcases hpU hpD with ⟨hmd, hlaw⟩
      refine ⟨hmd.congr_of_eventuallyEq hev, ?_⟩
      have hgerm : (w : Germ (𝓝 p) ℝ) = (u : Germ (𝓝 p) ℝ) := Germ.coe_eq.mpr hev
      rw [hgerm]
      exact hlaw
    have hwR : Satisfies I μ E R w := by
      filter_upwards [hvR, hnot_inter] with p hpV hpNI hpE
      have hpD : p ∉ D := fun h => hpNI ⟨h, hpE⟩
      have hev : w =ᶠ[𝓝 p] v := by
        filter_upwards [hD.isOpen_compl.mem_nhds hpD] with q hq
        have hqE : q ∈ E := by
          have : q ∈ D ∪ E := by rw [hDE]; trivial
          exact this.resolve_left hq
        exact hw_on_E q hqE
      rcases hpV hpE with ⟨hmd, hlaw⟩
      refine ⟨hmd.congr_of_eventuallyEq hev, ?_⟩
      have hgerm : (w : Germ (𝓝 p) ℝ) = (v : Germ (𝓝 p) ℝ) := Germ.coe_eq.mpr hev
      rw [hgerm]
      exact hlaw
    have hwm_eq : w ∘ m = b.val := by
      funext y
      have hmy : m y ∈ D := (hm ▸ mem_range_self y).1
      change w (m y) = b.val y
      rw [hw_on_D (m y) hmy]
      exact congrFun hum y
    have hws_eq : w ∘ s = f.val := by
      funext x
      have hsx : s x ∈ D := hs (mem_range_self x)
      change w (s x) = f.val x
      rw [hw_on_D (s x) hsx]
      exact congrFun hus x
    have hwt_eq : w ∘ t = g.val := by
      funext z
      have htz : t z ∈ E := ht (mem_range_self z)
      change w (t z) = g.val z
      rw [hw_on_E (t z) htz]
      exact congrFun hvt z
    refine ⟨w, hwC, hwL, hwR, ?_, hws_eq, hwt_eq⟩
    rw [hwm_eq]
    exact b.property

private lemma classicalObstruction_proof (n : ℕ) : ClassicalObstruction n := by
  intro M _ _ hne
  let f : Trace n M := ⟨fun _ => 1, contMDiff_const⟩
  let b : Trace n M := ⟨fun _ => 0, contMDiff_const⟩
  let g : Trace n M := ⟨fun _ => 1, contMDiff_const⟩
  refine ⟨f, b, g, ?_, ?_, ?_⟩
  · -- Oscillator n 0 (π / 2) f b via u(t, x) = cos t, v(t, x) = -sin t
    refine ⟨fun t _ => Real.cos t, fun t _ => -Real.sin t, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Real.continuous_cos.comp continuous_fst).continuousOn
    · exact (Real.continuous_sin.neg.comp continuous_fst).continuousOn
    · intro t _; exact contMDiff_const
    · intro t _ _
      exact ⟨Real.hasDerivAt_cos t, (Real.hasDerivAt_sin t).neg⟩
    · funext _; simp [f]
    · funext _; simp [b]
  · -- Oscillator n (π / 2) π b g via u(t, x) = -cos t, v(t, x) = sin t
    refine ⟨fun t _ => -Real.cos t, fun t _ => Real.sin t, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Real.continuous_cos.neg.comp continuous_fst).continuousOn
    · exact (Real.continuous_sin.comp continuous_fst).continuousOn
    · intro t _; exact contMDiff_const
    · intro t _ _
      refine ⟨?_, ?_⟩
      · have h := (Real.hasDerivAt_cos t).neg
        rw [neg_neg] at h
        exact h
      · simpa using Real.hasDerivAt_sin t
    · funext _; simp [b]
    · funext _; simp [g]
  · -- ¬ Oscillator n 0 π f g
    rintro ⟨u, v, huC, hvC, _, hderiv, hu0, huπ⟩
    rcases hne with ⟨x₀⟩
    let W : ℝ → ℝ := fun t => u t x₀ * Real.cos t - v t x₀ * Real.sin t
    have hWC : ContinuousOn W (Icc 0 π) := by
      have huC' : ContinuousOn (fun t => u t x₀) (Icc 0 π) :=
        huC.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun t ht => ⟨ht, trivial⟩)
      have hvC' : ContinuousOn (fun t => v t x₀) (Icc 0 π) :=
        hvC.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun t ht => ⟨ht, trivial⟩)
      exact (huC'.mul Real.continuous_cos.continuousOn).sub
        (hvC'.mul Real.continuous_sin.continuousOn)
    have hWd : ∀ t ∈ Ioo 0 π, HasDerivAt W 0 t := by
      intro t ht
      rcases hderiv t ht x₀ with ⟨hdu, hdv⟩
      have h1 := hdu.mul (Real.hasDerivAt_cos t)
      have h2 := hdv.mul (Real.hasDerivAt_sin t)
      have h3 := h1.sub h2
      have hzero : v t x₀ * Real.cos t + u t x₀ * -Real.sin t -
          (-u t x₀ * Real.sin t + v t x₀ * Real.cos t) = 0 := by ring
      rwa [hzero] at h3
    have hπpos : (0 : ℝ) < π := Real.pi_pos
    have hWdiff : DifferentiableOn ℝ W (Ioo 0 π) := fun t ht => (hWd t ht).differentiableAt.differentiableWithinAt
    rcases exists_deriv_eq_slope W hπpos hWC hWdiff with ⟨c, hc, hslope⟩
    rw [(hWd c hc).deriv] at hslope
    have hW0 : W 0 = 1 := by
      simp [W, congrFun hu0 x₀, f]
    have hWπ : W π = -1 := by
      simp [W, congrFun huπ x₀, g]
    rw [hW0, hWπ] at hslope
    have : (-1 - 1 : ℝ) / (π - 0) = 0 := hslope.symm
    have hne0 : π - 0 ≠ 0 := by linarith
    have hnum : (-1 - 1 : ℝ) = 0 := (div_eq_zero_iff.mp this).resolve_right hne0
    linarith

end OMA.S_mo_346936

theorem OMA.solution : type_of% @OMA.S_mo_346936.main := fun n =>
  ⟨OMA.S_mo_346936.traceComposition_proof n, OMA.S_mo_346936.classicalObstruction_proof n⟩
