import OMAStatements.S_arxiv_2609_36133
import Mathlib

namespace OMA.W219c

open Set MeasureTheory OMA.S_arxiv_2609_36133

theorem vol_disc : volume unitDisc = 1 := by
  unfold unitDisc
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]
  rw [show ((NNReal.pi : NNReal) : ENNReal) = ENNReal.ofReal Real.pi by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]]
  rw [← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ Real.pi_ne_zero,
    ENNReal.ofReal_one]

theorem G_sub : unitDisc \ {0} ⊆ unitDisc := sdiff_subset

theorem key : slicingValue unitDisc ≤ slicingValue (unitDisc \ {0}) := by
  apply le_sInf
  rintro c ⟨Ω, hΩ, rfl⟩
  have hS : Slicing unitDisc Ω := by
    refine ⟨fun t ht => ?_, hΩ.2⟩
    obtain ⟨a, b, c⟩ := hΩ.1 t ht
    exact ⟨a.trans G_sub, b, c⟩
  refine le_trans (sInf_le ⟨Ω, hS, rfl⟩) ?_
  unfold cost
  apply lintegral_mono
  intro t
  have := Measure.nullSingletonClass_hausdorff ℂ (by norm_num : (0 : ℝ) < 1)
  calc Measure.hausdorffMeasure 1 (unitDisc ∩ frontier (Ω t))
      ≤ Measure.hausdorffMeasure 1 ((unitDisc \ {0}) ∩ frontier (Ω t) ∪ {0}) := by
        apply measure_mono
        intro x hx
        by_cases h0 : x = 0
        · right; exact h0
        · left; exact ⟨⟨hx.1, h0⟩, hx.2⟩
    _ ≤ Measure.hausdorffMeasure 1 ((unitDisc \ {0}) ∩ frontier (Ω t)) +
          Measure.hausdorffMeasure 1 ({0} : Set ℂ) := measure_union_le _ _
    _ = Measure.hausdorffMeasure 1 ((unitDisc \ {0}) ∩ frontier (Ω t)) := by
        rw [measure_singleton, add_zero]

theorem not_disc : ¬ IsDisc (unitDisc \ {0}) := by
  rintro ⟨c, r, _, hcr⟩
  have hρ : 0 < Real.sqrt (1 / Real.pi) := Real.sqrt_pos.2 (by positivity)
  set ρ := Real.sqrt (1 / Real.pi)
  have hx : ((ρ / 2 : ℝ) : ℂ) ∈ unitDisc \ {0} := by
    refine ⟨?_, ?_⟩
    · simp only [unitDisc, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]; linarith
    · simp only [mem_singleton_iff, Complex.ofReal_eq_zero]; positivity
  have hy : (-((ρ / 2 : ℝ) : ℂ)) ∈ unitDisc \ {0} := by
    refine ⟨?_, ?_⟩
    · simp only [unitDisc, Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
        Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]; linarith
    · simp only [mem_singleton_iff, neg_eq_zero, Complex.ofReal_eq_zero]; positivity
  rw [hcr] at hx hy
  have hm := (convex_ball c r) hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h0 : (1 / 2 : ℝ) • ((ρ / 2 : ℝ) : ℂ) + (1 / 2 : ℝ) • (-((ρ / 2 : ℝ) : ℂ)) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rw [h0, ← hcr] at hm
  exact hm.2 rfl

theorem aux : ¬ (∀ G : Set Plane, IsOpen G → Bornology.IsBounded G → volume G = 1 →
      slicingValue G ≤ slicingValue unitDisc ∧
      slicingValue unitDisc = ENNReal.ofReal (2 / (3 * Real.sqrt Real.pi) * (1 + Real.log 4)) ∧
      (slicingValue G = slicingValue unitDisc ↔ IsDisc G)) := by
  intro h
  have hopen : IsOpen (unitDisc \ {0}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hbdd : Bornology.IsBounded (unitDisc \ {0}) := Metric.isBounded_ball.subset G_sub
  have hvol : volume (unitDisc \ {0}) = 1 := by
    rw [measure_sdiff_null (measure_singleton 0), vol_disc]
  obtain ⟨h1, -, h3⟩ := h _ hopen hbdd hvol
  exact not_disc (h3.1 (le_antisymm h1 key))

end OMA.W219c

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_36133.main) := OMA.W219c.aux
