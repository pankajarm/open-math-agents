import OMAStatements.S_arxiv_2008_08510
import Mathlib

namespace OMA.W298b

open Filter Topology

lemma sides (f : ℝ → ℝ) (r : ℝ) (hd : DifferentiableAt ℝ f r) (hr : f r = 0) (hneg : deriv f r < 0) :
    (∀ᶠ x in 𝓝[<] r, 0 < f x) ∧ (∀ᶠ x in 𝓝[>] r, f x < 0) := by
  have ht := hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt
  have hev : ∀ᶠ x in 𝓝[≠] r, slope f r x < 0 := ht.eventually (gt_mem_nhds hneg)
  constructor
  · have h1 : ∀ᶠ x in 𝓝[<] r, slope f r x < 0 :=
      nhdsWithin_mono _ (fun y (hy : y < r) => ne_of_lt hy) hev
    filter_upwards [h1, self_mem_nhdsWithin] with x hx hxr
    rw [slope_def_field, hr, sub_zero] at hx
    have hxr' : x - r < 0 := by simp only [Set.mem_Iio] at hxr; linarith
    by_contra hc
    push Not at hc
    have : 0 ≤ f x / (x - r) := div_nonneg_of_nonpos hc hxr'.le
    linarith
  · have h1 : ∀ᶠ x in 𝓝[>] r, slope f r x < 0 :=
      nhdsWithin_mono _ (fun y (hy : r < y) => ne_of_gt hy) hev
    filter_upwards [h1, self_mem_nhdsWithin] with x hx hxr
    rw [slope_def_field, hr, sub_zero] at hx
    have hxr' : 0 < x - r := by simp only [Set.mem_Ioi] at hxr; linarith
    by_contra hc
    push Not at hc
    have : 0 ≤ f x / (x - r) := div_nonneg hc hxr'.le
    linarith

lemma two_roots (b : ℝ) (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Set.Ioo 0 b))
    (hder : ∀ x ∈ Set.Ioo 0 b, f x = 0 → deriv f x < 0)
    (x1 x2 : ℝ) (h1 : x1 ∈ Set.Ioo 0 b) (h2 : x2 ∈ Set.Ioo 0 b) (hf1 : f x1 = 0) (hf2 : f x2 = 0)
    (hlt : x1 < x2) : False := by
  have hdiff : ∀ x ∈ Set.Ioo 0 b, DifferentiableAt ℝ f x := fun x hx =>
    (hf.differentiableOn (by norm_num)).differentiableAt (Ioo_mem_nhds hx.1 hx.2)
  have hcont : ∀ x ∈ Set.Ioo 0 b, ContinuousAt f x := fun x hx => (hdiff x hx).continuousAt
  -- a point p slightly right of x1 with f p < 0
  obtain ⟨p, hp, hpx⟩ : ∃ p, f p < 0 ∧ p ∈ Set.Ioo x1 x2 := by
    have := (sides f x1 (hdiff x1 h1) hf1 (hder x1 h1 hf1)).2
    exact (this.and (Ioo_mem_nhdsGT hlt)).exists
  set T := Set.Icc p x2 ∩ f ⁻¹' Set.Ici 0 with hT
  have hsub : Set.Icc p x2 ⊆ Set.Ioo 0 b := fun y hy =>
    ⟨by linarith [h1.1, hpx.1, hy.1], by linarith [h2.2, hy.2]⟩
  have hTc : IsClosed T :=
    ContinuousOn.preimage_isClosed_of_isClosed
      (fun y hy => (hcont y (hsub hy)).continuousWithinAt) isClosed_Icc isClosed_Ici
  have hTne : T.Nonempty := ⟨x2, ⟨⟨hpx.2.le, le_refl _⟩, by simp [hf2]⟩⟩
  have hTb : BddBelow T := ⟨p, fun y hy => hy.1.1⟩
  set c := sInf T with hc
  have hcT : c ∈ T := hTc.csInf_mem hTne hTb
  have hfc : 0 ≤ f c := hcT.2
  have hpc : p < c := by
    rcases eq_or_lt_of_le hcT.1.1 with h | h
    · rw [← h] at hfc; linarith
    · exact h
  have hleft : ∀ y, p ≤ y → y < c → f y < 0 := by
    intro y hpy hyc
    by_contra hneg
    push Not at hneg
    have : c ≤ y := csInf_le hTb ⟨⟨hpy, by linarith [hcT.1.2]⟩, hneg⟩
    linarith
  have hcI : c ∈ Set.Ioo 0 b := hsub hcT.1
  have hfc0 : f c = 0 := by
    by_contra hne
    have hcpos : 0 < f c := lt_of_le_of_ne hfc (Ne.symm hne)
    have hev : ∀ᶠ y in 𝓝[<] c, 0 < f y :=
      nhdsWithin_le_nhds ((hcont c hcI).eventually (lt_mem_nhds hcpos))
    obtain ⟨y, hy, hy2⟩ := (hev.and (Ioo_mem_nhdsLT hpc)).exists
    linarith [hleft y hy2.1.le hy2.2]
  have := (sides f c (hdiff c hcI) hfc0 (hder c hcI hfc0)).1
  obtain ⟨y, hy, hy2⟩ := (this.and (Ioo_mem_nhdsLT hpc)).exists
  linarith [hleft y hy2.1.le hy2.2]

end OMA.W298b

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_08510.main := by
  intro b f hf _ _ hex hder
  obtain ⟨x0, hx0, hfx0⟩ := hex
  refine ⟨x0, ⟨hx0, hfx0⟩, ?_⟩
  rintro y ⟨hy, hfy⟩
  rcases lt_trichotomy y x0 with h | h | h
  · exact (OMA.W298b.two_roots b f hf hder y x0 hy hx0 hfy hfx0 h).elim
  · exact h
  · exact (OMA.W298b.two_roots b f hf hder x0 y hx0 hy hfx0 hfy h).elim
