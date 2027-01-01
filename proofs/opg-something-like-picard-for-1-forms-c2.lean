import OMAStatements.S_opg_something_like_picard_for_1_forms_c2
import Mathlib

/-!
Proof. Key lemma `inj_mero`: an injective holomorphic function on a punctured disk around 0 is
meromorphic at 0. Pick z0 with |z0| = r/2; by the open mapping theorem the image of the disk
B(z0, r/4) contains a disk B(f z0, δ); by injectivity f omits it on 0 < |z| < r/4, so
h = 1/(f - f z0) is bounded there, extends holomorphically over 0 (Riemann), and f = f z0 + 1/h.
Then f' is meromorphic at 0, and the glued g agrees with f_j' near each point.
-/

open Metric Set Filter Topology

namespace PicardG3
theorem inj_mero (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (ball 0 r \ {0})) (hi : InjOn f (ball 0 r \ {0})) :
    MeromorphicAt f 0 := by
  set z0 : ℂ := ((r / 2 : ℝ) : ℂ) with hz0
  have hz0n : ‖z0‖ = r / 2 := by
    rw [hz0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hopen : IsOpen (ball (0:ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hfar : ∀ w ∈ ball z0 (r / 4), r / 4 < ‖w‖ := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have h2 : ‖z0‖ ≤ ‖z0 - w‖ + ‖w‖ := by
      calc ‖z0‖ = ‖(z0 - w) + w‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev] at h2
    linarith
  have hS : ball z0 (r / 4) ⊆ ball 0 r \ {0} := by
    intro w hw
    have hf := hfar w hw
    rw [mem_ball, dist_eq_norm] at hw
    have h1 : ‖w‖ ≤ ‖w - z0‖ + ‖z0‖ := by
      calc ‖w‖ = ‖(w - z0) + z0‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    refine ⟨by rw [mem_ball, dist_zero_right]; linarith, ?_⟩
    intro h0
    rw [mem_singleton_iff] at h0
    rw [h0, norm_zero] at hf
    linarith
  have hz0S : z0 ∈ ball z0 (r / 4) := mem_ball_self (by linarith)
  have han : AnalyticAt ℂ f z0 := hd.analyticAt (hopen.mem_nhds (hS hz0S))
  -- open mapping at z0
  have hmap : 𝓝 (f z0) ≤ map f (𝓝 z0) := by
    rcases han.eventually_constant_or_nhds_le_map_nhds with hc | hc
    · exfalso
      have hev : ∀ᶠ z in 𝓝 z0, z ∈ ball z0 (r / 4) ∧ f z = f z0 :=
        (isOpen_ball.eventually_mem hz0S).and hc
      have hev2 : ∀ᶠ z in 𝓝[≠] z0, (z ∈ ball z0 (r / 4) ∧ f z = f z0) ∧ z ≠ z0 :=
        (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
      obtain ⟨z, ⟨hzS, hzf⟩, hne⟩ := hev2.exists
      exact hne (hi (hS hzS) (hS hz0S) hzf)
    · exact hc
  have himg : f '' ball z0 (r / 4) ∈ 𝓝 (f z0) :=
    hmap (image_mem_map (isOpen_ball.mem_nhds hz0S))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp himg
  have hsmall : ball (0:ℂ) (r / 4) \ {0} ⊆ ball 0 r \ {0} := by
    intro z hz
    refine ⟨?_, hz.2⟩
    have := hz.1
    rw [mem_ball] at this ⊢
    linarith
  have hsep : ∀ z ∈ ball (0:ℂ) (r / 4) \ {0}, δ ≤ ‖f z - f z0‖ := by
    intro z hz
    by_contra hlt
    rw [not_le] at hlt
    have hmem : f z ∈ ball (f z0) δ := by rw [mem_ball, dist_eq_norm]; exact hlt
    obtain ⟨w, hwS, hwf⟩ := hδsub hmem
    have hwz : w = z := hi (hS hwS) (hsmall hz) hwf
    have h3 := hfar w hwS
    have h4 := hz.1
    rw [mem_ball, dist_zero_right] at h4
    rw [hwz] at h3
    linarith
  set h : ℂ → ℂ := fun z => (f z - f z0)⁻¹ with hh
  have hne : ∀ z ∈ ball (0:ℂ) (r / 4) \ {0}, f z - f z0 ≠ 0 := by
    intro z hz h0
    have := hsep z hz
    rw [h0, norm_zero] at this
    linarith
  have hdh : DifferentiableOn ℂ h (ball 0 (r / 4) \ {0}) :=
    ((hd.mono hsmall).sub_const (f z0)).inv hne
  have hbd : BddAbove (norm ∘ h '' (ball 0 (r / 4) \ {0})) := by
    refine ⟨δ⁻¹, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    simp only [Function.comp, hh, norm_inv]
    exact inv_anti₀ hδ (hsep z hz)
  have hball : ball (0:ℂ) (r / 4) ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ (by linarith)
  have hH := Complex.differentiableOn_update_limUnder_of_bddAbove hball hdh hbd
  have hHa := hH.analyticAt hball
  have hM : MeromorphicAt (fun z => f z0 + ((Function.update h 0 (limUnder (𝓝[≠] (0:ℂ)) h)) z)⁻¹) 0 :=
    (MeromorphicAt.const (f z0) 0).add hHa.meromorphicAt.inv
  refine hM.congr ?_
  have hev : {(0:ℂ)}ᶜ ∩ ball (0:ℂ) (r / 4) ∈ 𝓝[≠] (0:ℂ) := inter_mem_nhdsWithin _ hball
  filter_upwards [hev] with z hz
  have hz0' : z ≠ 0 := hz.1
  rw [Function.update_of_ne hz0', hh]
  simp only [inv_inv]
  ring

theorem glue_result : ∀ (n : ℕ) (U : Fin n → Set ℂ) (f : Fin n → ℂ → ℂ),
    (∀ j, IsOpen (U j)) → (⋃ j, U j) = ball (0 : ℂ) 1 \ {0} →
    (∀ j, DifferentiableOn ℂ (f j) (U j)) → (∀ j, Set.InjOn (f j) (U j)) →
    (∀ j k, ∀ z ∈ U j ∩ U k, deriv (f j) z = deriv (f k) z) →
    (∃ j, ∃ r : ℝ, 0 < r ∧ ball (0 : ℂ) r \ {0} ⊆ U j) →
      ∃ g : ℂ → ℂ, (∀ j, ∀ z ∈ U j, g z = deriv (f j) z) ∧
        DifferentiableOn ℂ g (ball (0 : ℂ) 1 \ {0}) ∧ MeromorphicAt g 0 := by
  intro n U f hU hcov hd hi hag hex
  obtain ⟨j0, r, hr, hsub⟩ := hex
  classical
  let g : ℂ → ℂ := fun z => if h : ∃ j, z ∈ U j then deriv (f (Classical.choose h)) z else 0
  have hg : ∀ j, ∀ z ∈ U j, g z = deriv (f j) z := by
    intro j z hz
    have h : ∃ j, z ∈ U j := ⟨j, hz⟩
    simp only [g, dif_pos h]
    exact hag _ _ z ⟨Classical.choose_spec h, hz⟩
  refine ⟨g, hg, ?_, ?_⟩
  · intro z hz
    rw [← hcov] at hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    have hev : deriv (f j) =ᶠ[𝓝 z] g := by
      filter_upwards [(hU j).mem_nhds hj] with w hw
      exact (hg j w hw).symm
    have hda : DifferentiableAt ℂ (deriv (f j)) z :=
      ((hd j).deriv (hU j)).differentiableAt ((hU j).mem_nhds hj)
    exact (hda.congr_of_eventuallyEq hev.symm).differentiableWithinAt
  · have hm : MeromorphicAt (f j0) 0 :=
      inj_mero (f j0) r hr ((hd j0).mono hsub) ((hi j0).mono hsub)
    refine hm.deriv.congr ?_
    have hball : ball (0:ℂ) r ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ hr
    filter_upwards [inter_mem_nhdsWithin ({(0:ℂ)}ᶜ) hball] with z hz
    exact (hg j0 z (hsub ⟨hz.2, hz.1⟩)).symm

end PicardG3

theorem OMA.solution : type_of% @OMA.S_opg_something_like_picard_for_1_forms_c2.main :=
  PicardG3.glue_result
