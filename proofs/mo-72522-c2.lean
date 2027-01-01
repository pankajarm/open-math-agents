import OMAStatements.S_mo_72522_c2
import Mathlib

namespace Q4Painleve

open Complex Set

/-- boundary integral of the rectangle with real range `[x1,x2]` and heights `a`, `b` -/
noncomputable def bd (f : ℂ → ℂ) (x1 x2 a b : ℝ) : ℂ :=
  (∫ x : ℝ in x1..x2, f (x + a * I)) - (∫ x : ℝ in x1..x2, f (x + b * I)) +
    I • (∫ y : ℝ in a..b, f (x2 + y * I)) - I • (∫ y : ℝ in a..b, f (x1 + y * I))

lemma bd_zero_of_not_mem (U : Set ℂ) (f : ℂ → ℂ) (hU : IsOpen U) (hc : ContinuousOn f U)
    (hd : DifferentiableOn ℂ f (U \ {z | z.im = 0})) (z w : ℂ) (hR : Rectangle z w ⊆ U)
    (h0 : (0 : ℝ) ∉ Ioo (min z.im w.im) (max z.im w.im)) :
    bd f z.re w.re z.im w.im = 0 := by
  have hopen : IsOpen (U \ {z : ℂ | z.im = 0}) :=
    hU.sdiff (isClosed_eq continuous_im continuous_const)
  unfold bd
  refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z w
    (hc.mono hR) ?_
  intro x hx
  rw [mem_reProdIm] at hx
  have hxU : x ∈ U := hR (by
    rw [Rectangle, mem_reProdIm, uIcc, uIcc]
    exact ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩)
  have hx0 : x.im ≠ 0 := fun h => h0 (h ▸ hx.2)
  have hx' : x ∈ U \ {z : ℂ | z.im = 0} := ⟨hxU, hx0⟩
  exact (hd.differentiableAt (hopen.mem_nhds hx')).differentiableWithinAt

lemma bd_zero (U : Set ℂ) (f : ℂ → ℂ) (hU : IsOpen U) (hc : ContinuousOn f U)
    (hd : DifferentiableOn ℂ f (U \ {z | z.im = 0})) (z w : ℂ) (hR : Rectangle z w ⊆ U) :
    bd f z.re w.re z.im w.im = 0 := by
  by_cases h0 : (0 : ℝ) ∈ Ioo (min z.im w.im) (max z.im w.im)
  · have h0' : (0 : ℝ) ∈ uIcc z.im w.im := Ioo_subset_Icc_self h0
    set p : ℂ := ⟨w.re, 0⟩
    set q : ℂ := ⟨z.re, 0⟩
    have hp : Rectangle z p ⊆ Rectangle z w := by
      intro x hx
      rw [Rectangle, mem_reProdIm] at hx ⊢
      exact ⟨hx.1, uIcc_subset_uIcc_left h0' hx.2⟩
    have hq : Rectangle q w ⊆ Rectangle z w := by
      intro x hx
      rw [Rectangle, mem_reProdIm] at hx ⊢
      exact ⟨hx.1, uIcc_subset_uIcc_right h0' hx.2⟩
    have h1 := bd_zero_of_not_mem U f hU hc hd z p (hp.trans hR) (by
      simp only [p]; rintro ⟨h1, h2⟩
      rcases le_total z.im 0 with h | h
      · rw [max_eq_right h] at h2; exact lt_irrefl _ h2
      · rw [min_eq_right h] at h1; exact lt_irrefl _ h1)
    have h2 := bd_zero_of_not_mem U f hU hc hd q w (hq.trans hR) (by
      simp only [q]; rintro ⟨h1, h2⟩
      rcases le_total w.im 0 with h | h
      · rw [max_eq_left h] at h2; exact lt_irrefl _ h2
      · rw [min_eq_left h] at h1; exact lt_irrefl _ h1)
    simp only [p, q] at h1 h2
    have hv : ∀ x : ℝ, x ∈ uIcc z.re w.re →
        ContinuousOn (fun y : ℝ => f (x + y * I)) (uIcc z.im w.im) := by
      intro x hx
      refine (hc.mono hR).comp (by fun_prop) ?_
      intro y hy
      rw [Rectangle, mem_reProdIm]
      simpa using ⟨hx, hy⟩
    have hint : ∀ x : ℝ, x ∈ uIcc z.re w.re →
        (∫ y : ℝ in z.im..w.im, f (x + y * I)) =
          (∫ y : ℝ in z.im..0, f (x + y * I)) + ∫ y : ℝ in (0:ℝ)..w.im, f (x + y * I) := by
      intro x hx
      have hcI := hv x hx
      rw [intervalIntegral.integral_add_adjacent_intervals]
      · exact (hcI.mono (uIcc_subset_uIcc_left h0')).intervalIntegrable
      · exact (hcI.mono (uIcc_subset_uIcc_right h0')).intervalIntegrable
    unfold bd at h1 h2 ⊢
    rw [hint w.re right_mem_uIcc, hint z.re left_mem_uIcc]
    linear_combination h1 + h2
  · exact bd_zero_of_not_mem U f hU hc hd z w hR h0

/-- Painleve for the real axis -/
lemma painleve_real (U : Set ℂ) (f : ℂ → ℂ) (hU : IsOpen U) (hc : ContinuousOn f U)
    (hd : DifferentiableOn ℂ f (U \ {z | z.im = 0})) : DifferentiableOn ℂ f U := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp ⟨?_, hc⟩
  intro z w hzw
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  exact bd_zero U f hU hc hd z w hzw

lemma mem_line_iff (a b z : ℂ) (hb : b ≠ 0) :
    (∃ t : ℝ, z = a + t * b) ↔ ((z - a) / b).im = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hb, ofReal_im]
  · intro h
    refine ⟨((z - a) / b).re, ?_⟩
    have : ((((z - a) / b).re : ℝ) : ℂ) = (z - a) / b := Complex.ext (by simp) (by simp [h])
    rw [this, div_mul_cancel₀ _ hb]
    ring

end Q4Painleve

open Q4Painleve in
theorem OMA.solution : type_of% @OMA.S_mo_72522_c2.main := by
  intro U f a b hb hU hc hd
  set φ : ℂ → ℂ := fun z => a + b * z
  set ψ : ℂ → ℂ := fun w => (w - a) / b
  have hφ : Continuous φ := by fun_prop
  have hφψ : ∀ w, φ (ψ w) = w := fun w => by
    simp only [φ, ψ]; field_simp; ring
  have hV : IsOpen (φ ⁻¹' U) := hU.preimage hφ
  have hgc : ContinuousOn (f ∘ φ) (φ ⁻¹' U) := hc.comp hφ.continuousOn (fun _ h => h)
  have hopen : IsOpen (U \ {z | ∃ t : ℝ, z = a + t * b}) := by
    have : {z | ∃ t : ℝ, z = a + t * b} = {z : ℂ | ((z - a) / b).im = 0} := by
      ext z; exact mem_line_iff a b z hb
    rw [this]
    exact hU.sdiff (isClosed_eq (by fun_prop) continuous_const)
  have hgd : DifferentiableOn ℂ (f ∘ φ) (φ ⁻¹' U \ {z | z.im = 0}) := by
    intro z hz
    have hmem : φ z ∈ U \ {z | ∃ t : ℝ, z = a + t * b} := by
      refine ⟨hz.1, fun h => hz.2 ?_⟩
      have := (mem_line_iff a b (φ z) hb).mp h
      simpa [φ, hb] using this
    have hfd : DifferentiableAt ℂ f (φ z) := hd.differentiableAt (hopen.mem_nhds hmem)
    exact (hfd.comp z (by fun_prop : DifferentiableAt ℂ φ z)).differentiableWithinAt
  have hg := painleve_real (φ ⁻¹' U) (f ∘ φ) hV hgc hgd
  intro w hw
  have hψw : ψ w ∈ φ ⁻¹' U := by simpa [Set.mem_preimage, hφψ] using hw
  have h1 : DifferentiableAt ℂ (f ∘ φ) (ψ w) := hg.differentiableAt (hV.mem_nhds hψw)
  have h2 : DifferentiableAt ℂ ((f ∘ φ) ∘ ψ) w := h1.comp w (by fun_prop)
  have h3 : (f ∘ φ) ∘ ψ = f := by ext w; simp [hφψ]
  rw [h3] at h2
  exact h2.differentiableWithinAt
