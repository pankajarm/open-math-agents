import OMAStatements.S_mo_398305_c2
import Mathlib

namespace MO398305C2

open MeasureTheory Metric Filter Topology OMA.S_mo_398305_c2

lemma bad_part : volume (S pBad 0) = 1 ∧ ∀ t : ℝ, t ≠ 0 → volume (S pBad t) = 0 := by
  refine ⟨?_, ?_⟩
  · have : S pBad 0 = Set.Icc 0 1 := by
      ext x; simp [S, pBad]
    rw [this, Real.volume_Icc_pi]
    simp
  · intro t ht
    have : S pBad t = ∅ := by
      ext x
      simp only [S, pBad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h
      have := h 0
      have : 0 < t ^ 2 := by positivity
      linarith
    rw [this, measure_empty]

lemma usc (d m : ℕ) (p : Fin m → (Fin d → ℝ) × ℝ → ℝ) (hp : ∀ i, Continuous (p i))
    (ε : ENNReal) (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → volume (S p t) ≤ volume (S p 0) + ε := by
  set S0 := S p 0 with hS0
  have hclosed : IsClosed S0 := by
    have : S0 = Set.Icc 0 1 ∩ ⋂ i, {x | 0 ≤ p i (x, 0)} := by
      ext x; simp [hS0, S]
    rw [this]
    exact isClosed_Icc.inter (isClosed_iInter fun i =>
      isClosed_le continuous_const ((hp i).comp (continuous_id.prodMk continuous_const)))
  have hbdd : Bornology.IsBounded S0 := (isBounded_Icc (0 : Fin d → ℝ) 1).subset (fun x hx => hx.1)
  have hfin : volume S0 ≠ ⊤ := hbdd.measure_lt_top.ne
  have ht := tendsto_measure_cthickening_of_isClosed (μ := volume)
    ⟨1, one_pos, (hbdd.cthickening (δ := 1)).measure_lt_top.ne⟩ hclosed
  have hlt : volume S0 < volume S0 + ε := ENNReal.lt_add_right hfin hε.ne'
  have hev := ht.eventually (gt_mem_nhds hlt)
  obtain ⟨η, hη, hηP⟩ := Metric.eventually_nhds_iff.1 hev
  set r := η / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrbound : volume (cthickening r S0) < volume S0 + ε :=
    hηP (by rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; linarith)
  set K := Set.Icc (0 : Fin d → ℝ) 1 ∩ (thickening r S0)ᶜ with hK
  have hKc : IsCompact K := isCompact_Icc.inter_right isOpen_thickening.isClosed_compl
  have hP : ∀ y ∈ K, ∀ᶠ z : ℝ × (Fin d → ℝ) in 𝓝 ((0 : ℝ), y), ∃ i, p i (z.2, z.1) < 0 := by
    intro y hy
    have hyS : y ∉ S0 := fun h => hy.2 (self_subset_thickening hr0 _ h)
    have : ∃ i, p i (y, 0) < 0 := by
      by_contra hcon
      push Not at hcon
      exact hyS ⟨hy.1, hcon⟩
    obtain ⟨i, hi⟩ := this
    have hc : Continuous (fun z : ℝ × (Fin d → ℝ) => p i (z.2, z.1)) :=
      (hp i).comp (continuous_snd.prodMk continuous_fst)
    have hopen := isOpen_lt hc (continuous_const (y := (0 : ℝ)))
    exact Filter.mem_of_superset (hopen.mem_nhds hi) (fun z hz => ⟨i, hz⟩)
  have htube := hKc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun (t : ℝ) (x : Fin d → ℝ) => ∃ i, p i (x, t) < 0) hP
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 htube
  refine ⟨δ, hδ, fun t htδ => ?_⟩
  have hsub : S p t ⊆ cthickening r S0 := by
    intro x hx
    apply thickening_subset_cthickening
    by_contra hxn
    obtain ⟨i, hi⟩ := hδP (by rw [Real.dist_eq, sub_zero]; exact htδ) x ⟨hx.1, hxn⟩
    exact absurd (hx.2 i) (not_le.2 hi)
  exact (measure_mono hsub).trans hrbound.le

end MO398305C2

theorem OMA.solution : type_of% @OMA.S_mo_398305_c2.main :=
  ⟨MO398305C2.bad_part, MO398305C2.usc⟩
