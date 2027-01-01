import OMAStatements.S_mo_450065_c2
import Mathlib

namespace MO450065

open MeasureTheory ProbabilityTheory Set

lemma pos_of_open (m : ℝ) {v : NNReal} (hv : v ≠ 0) {s : Set ℝ} (hs : IsOpen s) (hn : s.Nonempty) :
    0 < gaussianReal m v s := by
  rw [pos_iff_ne_zero]
  intro h
  exact (hs.measure_pos volume hn).ne' (gaussianReal_absolutelyContinuous' m hv h)

lemma law_pos {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {m : ℝ} {v : NNReal} (hv : v ≠ 0)
    (h : HasLaw X (gaussianReal m v) P) {s : Set ℝ} (hs : IsOpen s) (hn : s.Nonempty) :
    0 < P {ω | X ω ∈ s} := by
  change 0 < P (X ⁻¹' s)
  rw [← Measure.map_apply_of_aemeasurable h.aemeasurable hs.measurableSet, h.map_eq]
  exact pos_of_open m hv hs hn

end MO450065

open MeasureTheory ProbabilityTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_450065_c2.main := by
  intro Ω _ P W X θ z hθ hz hW hX t ht
  have hc : 0 < z * (1 - z) := mul_pos hz.1 (sub_pos.2 hz.2)
  have h1 := gaussianReal_const_mul (hW t ht.1.le) (z * (1 - z))
  have h2 := gaussianReal_const_add h1 (z + z * (1 - z) * t)
  have hv : ((z * (1 - z)) ^ 2 * t).toNNReal ≠ 0 := by
    have : 0 < (z * (1 - z)) ^ 2 * t := mul_pos (pow_pos hc 2) ht.1
    simpa using this
  have h3 : HasLaw (X t) (gaussianReal (z + z * (1 - z) * t) ((z * (1 - z)) ^ 2 * t).toNNReal) P := by
    have hae : X t =ᵐ[P] fun ω => z + z * (1 - z) * t + z * (1 - z) * W t ω := by
      filter_upwards [hX t ⟨ht.1.le, ht.2⟩] with ω hω
      rw [hω]; ring
    convert h2.congr hae using 2
    · ring
    · ext
      simp [Real.coe_toNNReal _ ht.1.le, Real.coe_toNNReal _ (mul_pos (pow_pos hc 2) ht.1).le]
  exact ⟨h3, MO450065.law_pos (s := Iio 0) hv h3 isOpen_Iio ⟨-1, show (-1 : ℝ) < 0 by norm_num⟩, MO450065.law_pos (s := Ioi 1) hv h3 isOpen_Ioi ⟨2, show (1 : ℝ) < 2 by norm_num⟩⟩
