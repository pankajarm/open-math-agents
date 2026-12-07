import OMAStatements.S_mo_419901
import Mathlib

namespace OMA.W246

open scoped Manifold Topology

theorem chain {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type} [TopologicalSpace P] [ChartedSpace E P]
    (X : (p : P) → TangentSpace (𝓘(ℝ, E)) p) (h : P → ℝ) (γ : ℝ → P) (t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t)
    (hX : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1 = X (γ t))
    (hh : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h (γ t)) :
    HasDerivAt (h ∘ γ) (OMA.S_mo_419901.lie X h (γ t)) t := by
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (h ∘ γ) t := hh.comp t hγ
  have hd : DifferentiableAt ℝ (h ∘ γ) t := mdifferentiableAt_iff_differentiableAt.mp hc
  have e : fderiv ℝ (h ∘ γ) t 1 = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h (γ t)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp t hh hγ]; rfl
  have : deriv (h ∘ γ) t = OMA.S_mo_419901.lie X h (γ t) := by
    rw [← fderiv_apply_one_eq_deriv, e, hX]
    rfl
  rw [← this]
  exact hd.hasDerivAt

theorem real_part (f g : ℝ → ℝ) (δ : ℝ)
    (hf : ∀ t, |t| < δ → HasDerivAt f (g t) t) (hf0 : f 0 = 0)
    (hg : ∀ t, t ≠ 0 → |t| < δ → t⁻¹ * g t < 0) :
    ∀ t, t ≠ 0 → |t| < δ → f t < 0 := by
  intro t ht htd
  have hin : ∀ s, s ∈ Set.uIcc 0 t → |s| < δ := by
    intro s hs
    rw [Set.mem_uIcc] at hs
    rw [abs_lt] at htd ⊢
    rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hcont : ContinuousOn f (Set.Icc t 0) := by
      intro s hs
      exact (hf s (hin s (by rw [Set.mem_uIcc]; right; exact hs))).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope f g hneg hcont (by
      intro s hs
      exact hf s (hin s (by rw [Set.mem_uIcc]; right; exact Set.Ioo_subset_Icc_self hs)))
    have hcne : c ≠ 0 := ne_of_lt hc.2
    have h1 := hg c hcne (hin c (by rw [Set.mem_uIcc]; right; exact Set.Ioo_subset_Icc_self hc))
    have hgc : 0 < g c := by
      have hcn : c⁻¹ < 0 := inv_lt_zero.mpr hc.2
      nlinarith
    rw [hcd, hf0] at hgc
    have hden : 0 < 0 - t := by linarith
    have := (div_pos_iff_of_pos_right hden).mp hgc
    linarith
  · have hcont : ContinuousOn f (Set.Icc 0 t) := by
      intro s hs
      exact (hf s (hin s (by rw [Set.mem_uIcc]; left; exact hs))).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope f g hpos hcont (by
      intro s hs
      exact hf s (hin s (by rw [Set.mem_uIcc]; left; exact Set.Ioo_subset_Icc_self hs)))
    have hcne : c ≠ 0 := ne_of_gt hc.1
    have h1 := hg c hcne (hin c (by rw [Set.mem_uIcc]; left; exact Set.Ioo_subset_Icc_self hc))
    have hgc : g c < 0 := by
      have hcn : 0 < c⁻¹ := inv_pos.mpr hc.1
      by_contra hh
      push Not at hh
      nlinarith
    rw [hcd, hf0] at hgc
    have hden : 0 < t - 0 := by linarith
    by_contra hh
    push Not at hh
    have : 0 ≤ (f t - 0) / (t - 0) := div_nonneg (by linarith) hden.le
    linarith

end OMA.W246

open scoped Manifold Topology in
theorem OMA.solution : type_of% @OMA.S_mo_419901.main := by
  intro E _ _ P _ _ _ X rho γ hev hlie h0 h1 h2
  have hg0 : HasDerivAt (OMA.S_mo_419901.lie X rho ∘ γ)
      (OMA.S_mo_419901.lie X (OMA.S_mo_419901.lie X rho) (γ 0)) 0 := by
    have := hev.self_of_nhds
    exact OMA.W246.chain X _ γ 0 this.1 this.2.1 hlie
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg0
  have hslope := hg0.eventually_lt_const h2
  simp only [zero_add, Function.comp_apply, h1, sub_zero, smul_eq_mul] at hslope
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
  obtain ⟨δ2, hδ2, hs⟩ := hslope
  obtain ⟨δ1, hδ1, hd⟩ := Metric.eventually_nhds_iff.mp hev
  have key := OMA.W246.real_part (rho ∘ γ) (OMA.S_mo_419901.lie X rho ∘ γ) (min δ1 δ2)
    (by
      intro t ht
      have ht1 : dist t 0 < δ1 := by
        rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le ht (min_le_left _ _)
      obtain ⟨a, b, c⟩ := hd ht1
      exact OMA.W246.chain X rho γ t a b c)
    (by simpa using h0)
    (by
      intro t ht htd
      have ht2 : dist t 0 < δ2 := by
        rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le htd (min_le_right _ _)
      exact hs ht2 ht)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
  intro t ht htne
  rw [Real.dist_eq, sub_zero] at ht
  exact key t htne ht

