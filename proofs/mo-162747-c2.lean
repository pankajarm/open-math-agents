import OMAStatements.S_mo_162747_c2
import Mathlib

namespace MO162747C2

open MeasureTheory Set Filter Topology Pointwise

/-- A subring of `ℝ` containing a neighbourhood of `0` is everything. -/
lemma eq_top_of_nhds (A : Subring ℝ) (h : (A : Set ℝ) ∈ 𝓝 (0 : ℝ)) : A = ⊤ := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h
  rw [eq_top_iff]
  intro y _
  obtain ⟨n, hn⟩ := exists_nat_gt (|y| / ε)
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (abs_nonneg y) hε.le) hn
  have hsmall : y / n ∈ (A : Set ℝ) := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hnpos,
      div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hε] at hn
    linarith
  have hy : y = (n : ℝ) * (y / n) := by field_simp
  rw [hy]
  exact A.mul_mem (natCast_mem A n) hsmall

lemma sub_sub (A : Subring ℝ) : (A : Set ℝ) - (A : Set ℝ) ⊆ A := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact A.sub_mem ha hb

lemma interior_empty (A : Subring ℝ) (hA : A ≠ ⊤) : interior (A : Set ℝ) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hxA : x ∈ (A : Set ℝ) := interior_subset hx
  apply hA
  apply eq_top_of_nhds
  have hnx : (A : Set ℝ) ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  have : (fun t => t + x) ⁻¹' (A : Set ℝ) ∈ 𝓝 (0 : ℝ) := by
    apply (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
    simpa using hnx
  filter_upwards [this] with t ht
  have : t = (t + x) - x := by ring
  rw [this]
  exact A.sub_mem ht hxA

lemma null (A : Subring ℝ) (hA : A ≠ ⊤) (hm : MeasurableSet (A : Set ℝ)) :
    volume (A : Set ℝ) = 0 := by
  by_contra hne
  have hpos : 0 < volume (A : Set ℝ) := pos_iff_ne_zero.mpr hne
  have hs : (A : Set ℝ) - (A : Set ℝ) ∈ 𝓝 (0 : ℝ) :=
    Measure.sub_mem_nhds_zero_of_addHaar_pos volume (A : Set ℝ) hm hpos
  exact hA (eq_top_of_nhds A (mem_of_superset hs (sub_sub A)))

end MO162747C2

theorem OMA.solution : type_of% @OMA.S_mo_162747_c2.main := fun A hA =>
  ⟨MO162747C2.interior_empty A hA, MO162747C2.null A hA⟩
