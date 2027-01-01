import OMAStatements.S_arxiv_2112_06529_c2
import Mathlib

open Filter Topology OMA.S_arxiv_2112_06529_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_06529_c2.main := by
  intro p q ap aq ω φ φ' φ'' hp hpq hφ hφ' hpos heq hT hB hT'
  set G : ℝ → ℝ := fun x => φ' x ^ 2 - 2 * F ω ap aq p q (φ x) with hG
  have hGd : ∀ x, HasDerivAt G 0 x := by
    intro x
    have h1 := (hφ' x).pow 2
    have h2 := (hφ x).pow 2
    have h3 := (hφ x).rpow_const (p := p + 1) (Or.inl (hpos x).ne')
    have h4 := (hφ x).rpow_const (p := q + 1) (Or.inl (hpos x).ne')
    have h5 := h1.sub ((((h2.const_mul (ω / 2)).sub (h3.const_mul (ap / (p + 1)))).sub
      (h4.const_mul (aq / (q + 1)))).const_mul 2)
    refine HasDerivAt.congr_deriv (h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)) ?_
    · simp [hG, F]
    · have e := heq x
      have hp1 : p + 1 ≠ 0 := by linarith
      have hq1 : q + 1 ≠ 0 := by linarith
      simp only [add_sub_cancel_right] at *
      have : φ'' x = ω * φ x - ap * φ x ^ p - aq * φ x ^ q := by linarith
      rw [this]; field_simp; ring
  have hconst : ∀ x y, G x = G y := by
    intro x y
    exact is_const_of_deriv_eq_zero (fun z => (hGd z).differentiableAt) (fun z => (hGd z).deriv) x y
  have hFc : Continuous (F ω ap aq p q) := by
    unfold F
    have a : Continuous (fun s : ℝ => s ^ (p + 1)) := Real.continuous_rpow_const (by linarith)
    have b : Continuous (fun s : ℝ => s ^ (q + 1)) := Real.continuous_rpow_const (by linarith)
    fun_prop
  have hF0 : F ω ap aq p q 0 = 0 := by
    unfold F
    rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; ring
  have hGlim : Tendsto G atTop (𝓝 0) := by
    have := (hT'.pow 2).sub ((hFc.tendsto 0).comp hT |>.const_mul 2)
    simpa [hF0] using this
  have hG0 : ∀ x, G x = 0 := by
    intro x
    have : Tendsto G atTop (𝓝 (G x)) := by
      have : G = fun _ => G x := funext fun y => hconst y x
      rw [this]; exact tendsto_const_nhds
    exact tendsto_nhds_unique this hGlim
  refine ⟨fun x => by have := hG0 x; simp only [hG] at this; linarith, ?_⟩
  -- a maximum point
  have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt
  have hev : ∀ᶠ x in Filter.cocompact ℝ, φ x ≤ φ 0 := by
    rw [cocompact_eq_atBot_atTop]
    have h0 := hpos 0
    exact Filter.eventually_sup.mpr ⟨(hB.eventually (ge_mem_nhds h0)), hT.eventually (ge_mem_nhds h0)⟩
  obtain ⟨x0, hx0⟩ := hcont.exists_forall_ge' 0 hev
  have hmax : IsLocalMax φ x0 := Filter.Eventually.of_forall hx0
  have hd : φ' x0 = 0 := by
    rw [← (hφ x0).deriv]; exact hmax.deriv_eq_zero
  refine ⟨φ x0, hpos x0, ?_⟩
  have := hG0 x0
  simp only [hG, hd] at this
  linarith
