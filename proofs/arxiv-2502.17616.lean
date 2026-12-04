import OMAStatements.S_arxiv_2502_17616
import Mathlib

namespace OMA.W254

open MeasureTheory

theorem imKer_vol : volume ((LinearMap.ker Complex.imLm : Submodule ℝ ℂ) : Set ℂ) = 0 := by
  apply Measure.addHaar_submodule
  intro h
  have : Complex.I ∈ LinearMap.ker Complex.imLm := by rw [h]; trivial
  simp at this

theorem arc_null (K : Set ℂ) (hK : OMA.S_arxiv_2502_17616.IsSmoothJordanArc K) :
    volume K = 0 := by
  obtain ⟨γ, α, C, -, -, -, -, himg, hdiff, -, -⟩ := hK
  set s : Set ℂ := {z : ℂ | z.re ∈ Set.Icc (0:ℝ) 1 ∧ z.im = 0} with hs
  have hs0 : volume s = 0 := by
    apply measure_mono_null _ imKer_vol
    intro z hz
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    simpa using hz.2
  have hg : DifferentiableOn ℝ (fun z : ℂ => γ z.re) s := by
    have h1 : DifferentiableOn ℝ (fun z : ℂ => Complex.reCLM z) s :=
      Complex.reCLM.differentiable.differentiableOn
    exact hdiff.comp h1 (fun z hz => hz.1)
  have himg0 : volume ((fun z : ℂ => γ z.re) '' s) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hg hs0
  apply measure_mono_null _ himg0
  rw [← himg]
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨(t : ℂ), ⟨by simpa using ht, by simp⟩, by simp⟩

theorem aux (K : Set ℂ) (hK : OMA.S_arxiv_2502_17616.IsSmoothJordanArc K) (a : ℂ)
    (ha : a ∈ K) (f : ℂ → ℂ) (hf : OMA.S_arxiv_2502_17616.IsUniformization K a f) : False := by
  obtain ⟨hbij, -, hcont, -, -⟩ := hf
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hcont
  have hnull := arc_null K hK
  -- find z not in K close to a
  have hex : ∃ z, z ∉ K ∧ dist z a < 1 / (|B| + 1) := by
    by_contra hcon
    push Not at hcon
    have hsub : Metric.ball a (1 / (|B| + 1)) ⊆ K := by
      intro z hz
      by_contra hzK
      exact absurd (hcon z hzK) (not_le.mpr hz)
    have hpos : 0 < volume (Metric.ball a (1 / (|B| + 1))) :=
      Metric.measure_ball_pos volume a (by positivity)
    have := measure_mono_null hsub hnull
    exact (ne_of_gt hpos) this
  obtain ⟨z, hzK, hdz⟩ := hex
  have hza : z ≠ a := fun h => hzK (h ▸ ha)
  have hmem : (z - a)⁻¹ ∈ insert (0:ℂ) ((fun z : ℂ => (z - a)⁻¹) '' Kᶜ) :=
    Or.inr ⟨z, hzK, rfl⟩
  obtain ⟨u, hu, hfu⟩ := hbij.surjOn hmem
  have hu' : u ∈ Metric.closedBall (0:ℂ) 1 := Metric.ball_subset_closedBall hu
  have h1 := hB u hu'
  rw [hfu, norm_inv] at h1
  have hd : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
  have hd2 : ‖z - a‖ < 1 / (|B| + 1) := by rwa [← dist_eq_norm]
  have hB0 : 0 < |B| + 1 := by positivity
  have : |B| + 1 < ‖z - a‖⁻¹ := by
    rw [lt_inv_comm₀ hB0 hd]; simpa using hd2
  have := le_abs_self B
  linarith

end OMA.W254

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_17616.main := by
  intro K hK a ha f hf
  exact (OMA.W254.aux K hK a ha f hf).elim
