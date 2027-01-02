import OMAStatements.S_arxiv_2606_23089_c2
import Mathlib

namespace SaddleTables

open OMA.S_arxiv_2606_23089_c2

/-- A separable surface built from two valleys is a saddle in the repaired sense. -/
private lemma saddle_of_valleys {g h : ℝ → ℝ} (hg : Valley g) (hh : Valley h) :
    Saddle (fun p : Point => g p.1 - h p.2) := by
  constructor
  · intro y
    refine ⟨fun u hu v hv huv => ?_, fun u hu v hv huv => ?_⟩
    · have := hg.1 hu hv huv; simp only []; linarith
    · have := hg.2 hu hv huv; simp only []; linarith
  · intro x
    refine ⟨fun u hu v hv huv => ?_, fun u hu v hv huv => ?_⟩
    · have := hh.1 hu hv huv; simp only []; linarith
    · have := hh.2 hu hv huv; simp only []; linarith

/-- A continuous valley has, for each `a > 0`, a chord of length `a` at one height, centred
inside the interval of radius `a / 2`. -/
private lemma valley_chord {g : ℝ → ℝ} (hgc : Continuous g) (hg : Valley g) {a : ℝ}
    (ha : 0 < a) : ∃ c : ℝ, |c| < a / 2 ∧ g (c + a / 2) = g (c - a / 2) := by
  have hs : (0 : ℝ) < a / 2 := by linarith
  have hcont : ContinuousOn (fun c : ℝ => g (c + a / 2) - g (c - a / 2))
      (Set.Icc (-(a / 2)) (a / 2)) := by fun_prop
  have h1 : g (-(a / 2) + a / 2) - g (-(a / 2) - a / 2) < 0 := by
    have := hg.1 (show -(a / 2) - a / 2 ∈ Set.Iic (0 : ℝ) by simp; linarith)
      (show -(a / 2) + a / 2 ∈ Set.Iic (0 : ℝ) by simp) (by linarith)
    linarith
  have h2 : 0 < g (a / 2 + a / 2) - g (a / 2 - a / 2) := by
    have := hg.2 (show a / 2 - a / 2 ∈ Set.Ici (0 : ℝ) by simp)
      (show a / 2 + a / 2 ∈ Set.Ici (0 : ℝ) by simp; linarith) (by linarith)
    linarith
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo (by linarith : -(a / 2) ≤ a / 2) hcont ⟨h1, h2⟩
  exact ⟨c, abs_lt.2 ⟨hc.1, hc.2⟩, by
    have : g (c + a / 2) - g (c - a / 2) = 0 := hc0
    linarith⟩

/-- A strictly monotone continuous family with a sign change has a continuous zero curve. -/
private lemma implicit_zero (U : ℝ → ℝ → ℝ) (hU : Continuous fun p : ℝ × ℝ => U p.1 p.2)
    {lo hi : ℝ} (hl : lo < hi) (hmono : ∀ y, StrictMonoOn (fun x => U x y) (Set.Icc lo hi))
    (hneg : ∀ y, U lo y < 0) (hpos : ∀ y, 0 < U hi y) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ y, F y ∈ Set.Ioo lo hi ∧ U (F y) y = 0 := by
  have hex : ∀ y : ℝ, ∃ x, x ∈ Set.Ioo lo hi ∧ U x y = 0 := by
    intro y
    have hc : ContinuousOn (fun x => U x y) (Set.Icc lo hi) :=
      (hU.comp (by fun_prop : Continuous fun x : ℝ => ((x, y) : ℝ × ℝ))).continuousOn
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo hl.le hc ⟨hneg y, hpos y⟩
    exact ⟨x, hx, hx0⟩
  choose F hmem hzero using hex
  have hIcc : ∀ y, F y ∈ Set.Icc lo hi := fun y => ⟨(hmem y).1.le, (hmem y).2.le⟩
  have keylt : ∀ (y x : ℝ), x ∈ Set.Icc lo hi → U x y < 0 → x < F y := by
    intro y x hx hlt
    have h : (fun x => U x y) x < (fun x => U x y) (F y) := by
      simp only []; rw [hzero y]; exact hlt
    exact ((hmono y).lt_iff_lt hx (hIcc y)).1 h
  have keygt : ∀ (y x : ℝ), x ∈ Set.Icc lo hi → 0 < U x y → F y < x := by
    intro y x hx hlt
    have h : (fun x => U x y) (F y) < (fun x => U x y) x := by
      simp only []; rw [hzero y]; exact hlt
    exact ((hmono y).lt_iff_lt (hIcc y) hx).1 h
  refine ⟨F, continuous_iff_continuousAt.2 fun z => Metric.tendsto_nhds.2 fun ε hε => ?_,
    fun y => ⟨hmem y, hzero y⟩⟩
  obtain ⟨hz1, hz2⟩ := hmem z
  set d : ℝ := min (ε / 2) (min ((F z - lo) / 2) ((hi - F z) / 2)) with hd
  have hd0 : 0 < d := by
    refine lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hdε : d ≤ ε / 2 := min_le_left _ _
  have hdlo : d ≤ (F z - lo) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hdhi : d ≤ (hi - F z) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hm1 : F z - d ∈ Set.Icc lo hi := ⟨by linarith, by linarith⟩
  have hm2 : F z + d ∈ Set.Icc lo hi := ⟨by linarith, by linarith⟩
  have hA : U (F z - d) z < 0 := by
    have := (hmono z) hm1 (hIcc z) (by linarith : F z - d < F z)
    simp only [] at this; rw [hzero z] at this; exact this
  have hB : 0 < U (F z + d) z := by
    have := (hmono z) (hIcc z) hm2 (by linarith : F z < F z + d)
    simp only [] at this; rw [hzero z] at this; exact this
  have c1 : ContinuousAt (fun y => U (F z - d) y) z :=
    (hU.comp (by fun_prop : Continuous fun y : ℝ => ((F z - d, y) : ℝ × ℝ))).continuousAt
  have c2 : ContinuousAt (fun y => U (F z + d) y) z :=
    (hU.comp (by fun_prop : Continuous fun y : ℝ => ((F z + d, y) : ℝ × ℝ))).continuousAt
  have e1 : ∀ᶠ y in nhds z, U (F z - d) y < 0 := c1 (Iio_mem_nhds hA)
  have e2 : ∀ᶠ y in nhds z, 0 < U (F z + d) y := c2 (Ioi_mem_nhds hB)
  filter_upwards [e1, e2] with y h1 h2
  have k1 : F z - d < F y := keylt y _ hm1 h1
  have k2 : F y < F z + d := keygt y _ hm2 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Three vertices of an axis-parallel square level, on an arbitrary saddle in the repaired
sense. -/
private lemma level3_of_saddle {f : Point → ℝ} (hf : Continuous f) (hS : Saddle f) {a : ℝ}
    (ha : 0 < a) : ∃ c : Point, |c.1| < a / 2 ∧ |c.2| < a / 2 ∧ Level3 f a c := by
  have hs : (0 : ℝ) < a / 2 := by linarith
  set U : ℝ → ℝ → ℝ := fun u v => f (u + a / 2, v + a / 2) - f (u - a / 2, v + a / 2) with hUdef
  have hUc : Continuous fun p : ℝ × ℝ => U p.1 p.2 := by
    simp only [hUdef]
    exact (hf.comp (by fun_prop)).sub (hf.comp (by fun_prop))
  have hmono : ∀ v, StrictMonoOn (fun u => U u v) (Set.Icc (-(a / 2)) (a / 2)) := by
    intro v u hu w hw huw
    have h1 := (hS.1 (v + a / 2)).2 (show u + a / 2 ∈ Set.Ici (0 : ℝ) by
        simp only [Set.mem_Ici]; have := hu.1; linarith)
      (show w + a / 2 ∈ Set.Ici (0 : ℝ) by
        simp only [Set.mem_Ici]; have := hw.1; linarith) (by linarith)
    have h2 := (hS.1 (v + a / 2)).1 (show u - a / 2 ∈ Set.Iic (0 : ℝ) by
        simp only [Set.mem_Iic]; have := hu.2; linarith)
      (show w - a / 2 ∈ Set.Iic (0 : ℝ) by
        simp only [Set.mem_Iic]; have := hw.2; linarith) (by linarith)
    simp only [hUdef] at *
    linarith
  have hneg : ∀ v, U (-(a / 2)) v < 0 := by
    intro v
    have := (hS.1 (v + a / 2)).1 (show -(a / 2) - a / 2 ∈ Set.Iic (0 : ℝ) by
        simp only [Set.mem_Iic]; linarith)
      (show -(a / 2) + a / 2 ∈ Set.Iic (0 : ℝ) by simp) (by linarith)
    simp only [hUdef]
    linarith
  have hpos : ∀ v, 0 < U (a / 2) v := by
    intro v
    have := (hS.1 (v + a / 2)).2 (show a / 2 - a / 2 ∈ Set.Ici (0 : ℝ) by simp)
      (show a / 2 + a / 2 ∈ Set.Ici (0 : ℝ) by simp only [Set.mem_Ici]; linarith) (by linarith)
    simp only [hUdef]
    linarith
  obtain ⟨F, hFc, hF⟩ := implicit_zero U hUc (by linarith : -(a / 2) < a / 2) hmono hneg hpos
  set V : ℝ → ℝ := fun v => f (F v - a / 2, v + a / 2) - f (F v - a / 2, v - a / 2) with hVdef
  have hVc : Continuous V := by
    simp only [hVdef]
    exact (hf.comp (by fun_prop)).sub (hf.comp (by fun_prop))
  have hV1 : 0 < V (-(a / 2)) := by
    have := (hS.2 (F (-(a / 2)) - a / 2)).1 (show -(a / 2) - a / 2 ∈ Set.Iic (0 : ℝ) by
        simp only [Set.mem_Iic]; linarith)
      (show -(a / 2) + a / 2 ∈ Set.Iic (0 : ℝ) by simp) (by linarith)
    simp only [hVdef]
    linarith
  have hV2 : V (a / 2) < 0 := by
    have := (hS.2 (F (a / 2) - a / 2)).2 (show a / 2 - a / 2 ∈ Set.Ici (0 : ℝ) by simp)
      (show a / 2 + a / 2 ∈ Set.Ici (0 : ℝ) by simp only [Set.mem_Ici]; linarith) (by linarith)
    simp only [hVdef]
    linarith
  obtain ⟨v, hv, hv0⟩ :=
    intermediate_value_Ioo' (by linarith : -(a / 2) ≤ a / 2) hVc.continuousOn ⟨hV2, hV1⟩
  refine ⟨(F v, v), ?_, abs_lt.2 ⟨hv.1, hv.2⟩, ?_, ?_⟩
  · exact abs_lt.2 ⟨(hF v).1.1, (hF v).1.2⟩
  · have h := (hF v).2
    simp only [hUdef] at h
    have : f (F v + a / 2, v + a / 2) - f (F v - a / 2, v + a / 2) = 0 := h
    linarith
  · have : f (F v - a / 2, v + a / 2) - f (F v - a / 2, v - a / 2) = 0 := hv0
    linarith

end SaddleTables

open SaddleTables OMA.S_arxiv_2606_23089_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_23089_c2.main := by
  refine ⟨⟨fun p => (|p.1| + max p.1 0) - (|p.2| + max p.2 0), by fun_prop, ?_, ?_⟩,
    fun g h hgc hhc hg hh => ⟨saddle_of_valleys hg hh, fun a ha => ?_⟩,
    fun f hf hS a ha => level3_of_saddle hf hS ha⟩
  · have hv : Valley (fun t : ℝ => |t| + max t 0) := by
      constructor
      · intro u hu v hv huv
        simp only [Set.mem_Iic] at hu hv
        dsimp only
        rw [abs_of_nonpos hu, abs_of_nonpos hv, max_eq_right hu, max_eq_right hv]
        linarith
      · intro u hu v hv huv
        simp only [Set.mem_Ici] at hu hv
        dsimp only
        rw [abs_of_nonneg hu, abs_of_nonneg hv, max_eq_left hu, max_eq_left hv]
        linarith
    exact saddle_of_valleys hv hv
  · norm_num
  · obtain ⟨c1, hc1, hgc1⟩ := valley_chord hgc hg ha
    obtain ⟨c2, hc2, hhc2⟩ := valley_chord hhc hh ha
    exact ⟨(c1, c2), hc1, hc2, by simp only []; linarith, by simp only []; linarith,
      by simp only []; linarith⟩
