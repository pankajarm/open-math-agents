import OMAStatements.S_arxiv_2604_17599_c2
import Mathlib

/-
Route (standard, as in Lee-Sormani 2014): the Hawking mass has derivative f' f^2 scal / 4, so it is
nondecreasing from 0 at the center; it is bounded by its limit m, which gives both bounds on f'^2.
If m = 0 then f' = 1 for r > 0 and the mean value theorem gives f r = r.
-/

namespace K2_2604

open OMA.S_arxiv_2604_17599_c2 Filter Topology Set

theorem hawking_deriv (f : ℝ → ℝ) (hd1 : Differentiable ℝ f) (hd2 : Differentiable ℝ (deriv f))
    (r : ℝ) : HasDerivAt (hawking f)
      (deriv f r * (1 - deriv f r ^ 2 - 2 * f r * deriv (deriv f) r) / 2) r := by
  have h1 := (hd1 r).hasDerivAt
  have h2 := (hd2 r).hasDerivAt
  have h3 : HasDerivAt (fun x => deriv f x ^ 2) (2 * deriv f r * deriv (deriv f) r) r := by
    exact (h2.fun_pow 2).congr_deriv (by norm_num)
  have h4 : HasDerivAt (fun x => 1 - deriv f x ^ 2) (0 - 2 * deriv f r * deriv (deriv f) r) r :=
    (hasDerivAt_const r (1 : ℝ)).fun_sub h3
  have h5 := (h1.fun_mul h4).div_const 2
  have e : hawking f = fun x => f x * (1 - deriv f x ^ 2) / 2 := rfl
  rw [e]
  exact h5.congr_deriv (by ring)

theorem solve (f : ℝ → ℝ) (m : ℝ) (hf : ContDiff ℝ 2 f) (h0 : f 0 = 0) (_h1 : deriv f 0 = 1)
    (hpos : ∀ r > 0, 0 < f r) (hdpos : ∀ r > 0, 0 < deriv f r) (hR : ∀ r > 0, 0 ≤ scal f r)
    (hT : Tendsto (hawking f) atTop (𝓝 m)) :
    0 ≤ m ∧
    (∀ r > 0, 0 ≤ hawking f r ∧ hawking f r ≤ m ∧
      1 - 2 * m / f r ≤ deriv f r ^ 2 ∧ deriv f r ^ 2 ≤ 1) ∧
    (m = 0 → ∀ r ≥ 0, f r = r) := by
  have hd1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv f) := by
    have h := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) f from hf)).2.2
    exact h.differentiable (by norm_num)
  have hHd : ∀ r, HasDerivAt (hawking f) _ r := hawking_deriv f hd1 hd2
  have hHdiff : Differentiable ℝ (hawking f) := fun r => (hHd r).differentiableAt
  have hmono : MonotoneOn (hawking f) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hHdiff.continuous.continuousOn
      hHdiff.differentiableOn
    intro r hr
    rw [interior_Ici, mem_Ioi] at hr
    rw [(hHd r).deriv]
    have hfr := hpos r hr
    have hs := hR r hr
    unfold scal at hs
    have hX : 0 ≤ 1 - deriv f r ^ 2 - 2 * f r * deriv (deriv f) r := by
      have hf2 : 0 < f r ^ 2 := by positivity
      have := div_nonneg_iff.1 hs
      rcases this with ⟨ha, _⟩ | ⟨_, hb⟩
      · linarith
      · linarith
    have := (hdpos r hr).le
    positivity
  have hH0 : hawking f 0 = 0 := by simp [hawking, h0]
  have hle : ∀ r > 0, 0 ≤ hawking f r ∧ hawking f r ≤ m := by
    intro r hr
    refine ⟨?_, ?_⟩
    · rw [← hH0]; exact hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hr.le) hr.le
    · apply ge_of_tendsto hT
      rw [eventually_atTop]
      exact ⟨r, fun s hs => hmono (mem_Ici.2 hr.le) (mem_Ici.2 (hr.le.trans hs)) hs⟩
  have hbounds : ∀ r > 0, 0 ≤ hawking f r ∧ hawking f r ≤ m ∧
      1 - 2 * m / f r ≤ deriv f r ^ 2 ∧ deriv f r ^ 2 ≤ 1 := by
    intro r hr
    obtain ⟨ha, hb⟩ := hle r hr
    have hfr := hpos r hr
    unfold hawking at ha hb
    refine ⟨ha, hb, ?_, ?_⟩
    · have : 1 - deriv f r ^ 2 ≤ 2 * m / f r := by
        rw [le_div_iff₀ hfr]; nlinarith
      linarith
    · have : 0 ≤ 1 - deriv f r ^ 2 := by
        by_contra hc
        push Not at hc
        have : f r * (1 - deriv f r ^ 2) < 0 := mul_neg_of_pos_of_neg hfr hc
        linarith
      linarith
  refine ⟨?_, hbounds, ?_⟩
  · obtain ⟨ha, hb⟩ := hle 1 one_pos
    linarith
  · intro hm r hr
    have hd_one : ∀ s > 0, deriv f s = 1 := by
      intro s hs
      obtain ⟨ha, hb, -, -⟩ := hbounds s hs
      rw [hm] at hb
      have hz : f s * (1 - deriv f s ^ 2) = 0 := by unfold hawking at ha hb; linarith
      have hfs := hpos s hs
      have : 1 - deriv f s ^ 2 = 0 := by
        rcases mul_eq_zero.1 hz with h | h
        · linarith
        · exact h
      have hds := hdpos s hs
      nlinarith
    rcases hr.lt_or_eq with hr' | hr'
    · have hg : Differentiable ℝ (fun x => f x - x) := hd1.sub differentiable_id
      obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (fun x => f x - x) hr'
        hg.continuous.continuousOn (hg.differentiableOn.mono Ioo_subset_Icc_self)
      have hdc : deriv (fun x => f x - x) c = 0 := by
        have hD : HasDerivAt (fun x => f x - x) (deriv f c - 1) c :=
          (hd1 c).hasDerivAt.fun_sub (hasDerivAt_id c)
        rw [hD.deriv, hd_one c hc.1]
        ring
      rw [hdc, h0] at hcd
      have hne : r - 0 ≠ 0 := by linarith
      field_simp at hcd
      linarith
    · rw [← hr', h0]

end K2_2604

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_17599_c2.main :=
  fun f m hf h0 h1 hpos hdpos hR hT => K2_2604.solve f m hf h0 h1 hpos hdpos hR hT
