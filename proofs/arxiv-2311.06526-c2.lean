import OMAStatements.S_arxiv_2311_06526_c2
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2311_06526_c2

private lemma atPeak {f : ℝ → ℝ} {t L : ℝ} (ht : 0 < t)
    (hpeak : ∀ s, 0 ≤ s → s ≤ t → f s ≤ f t) (h : upper f t L) : 0 ≤ L := by
  by_contra! hn
  obtain ⟨δ,hδ,hest⟩ := h (-L/2) (by linarith)
  let s := min δ t / 2
  have hs : 0 < s := half_pos (lt_min hδ ht)
  have hsδ : s < δ := by unfold s; linarith [min_le_left δ t]
  have hst : s ≤ t := by unfold s; linarith [min_le_right δ t]
  have hh := hest s hs hsδ hst
  have neg := mul_neg_of_pos_of_neg hs (show L + -L/2 < 0 by linarith)
  linarith [hpeak (t-s) (by linarith) (by linarith)]

private lemma below {χ ξ l μ K U m q : ℝ} (hχ : 0 < χ) (hξ : 0 < ξ)
    (hk : 0 ≤ K) (hd : (2*χ-ξ)^2 < 4*χ*μ) (hl : 4*χ*l ≤ (4*χ*μ-(2*χ-ξ)^2)*K^2)
    (hu : K < U) (hm : m ≤ U) (hq : m^2 ≤ q) : rate χ ξ l μ U m q < 0 := by
  have hb : 4*χ*(χ*(U^2-q) - ξ*(1+U)*(U-m)) ≤ (2*χ-ξ)^2*U^2 := by
    linarith only [sq_nonneg (2*χ*m - ξ*U),
      mul_nonneg (sq_nonneg χ) (sub_nonneg.mpr hq),
      mul_nonneg (mul_nonneg hχ.le hξ.le) (sub_nonneg.mpr hm)]
  have hgap := mul_lt_mul_of_pos_left (show K^2 < U^2 by nlinarith) (sub_pos.mpr hd)
  unfold rate
  apply mul_neg_of_pos_of_neg (hk.trans_lt hu)
  refine neg_of_mul_neg_right ?_ (by linarith : 0 ≤ 4*χ)
  linarith only [hb, hgap, hl]

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_06526_c2.main := by
  intro X u m q T χ ξ l μ K hχ hξ _ _ _ hk hd hl init hpeak test
  obtain ⟨t,x,ht,htT,maximal⟩ := hpeak
  have bound : u t x ≤ K := by
    by_contra! h
    have hp : 0 < t := lt_of_le_of_ne ht (fun he => h.not_ge (he ▸ init x))
    obtain ⟨hm,hq,hupper⟩ := test t hp htT x (maximal t ht htT)
    have hr := atPeak hp (fun s hs hst => maximal s hs (hst.trans htT) x) hupper
    exact (below hχ hξ hk hd hl h hm hq).not_ge hr
  exact fun s hs hst y => (maximal s hs hst y).trans bound
