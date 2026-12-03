import OMAStatements.S_mo_289930
import Mathlib

namespace OMA.W256
open MeasureTheory Classical

noncomputable def PB : Measure Bool :=
  (3⁻¹ : ENNReal) • Measure.dirac false + (2 / 3 : ENNReal) • Measure.dirac true

theorem PB_apply (s : Set Bool) :
    PB s = (if false ∈ s then (3⁻¹ : ENNReal) else 0) + (if true ∈ s then (2 / 3 : ENNReal) else 0) := by
  simp only [PB, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply', MeasurableSet.of_discrete,
    smul_eq_mul, Set.indicator]
  split_ifs <;> simp

theorem third_add : (3⁻¹ : ENNReal) + 2 / 3 = 1 := by
  rw [div_eq_mul_inv, show (3⁻¹ : ENNReal) + 2 * 3⁻¹ = 3 * 3⁻¹ by ring]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

instance PB_prob : IsProbabilityMeasure PB := ⟨by
  rw [PB_apply]; simp only [Set.mem_univ, if_true]; exact third_add⟩

theorem ne13 : (2 / 3 : ENNReal) ≠ 3⁻¹ := by
  intro h
  have := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_div, ENNReal.toReal_inv] at this
  norm_num at this

theorem third_ne0 : (3⁻¹ : ENNReal) ≠ 0 := by simp

theorem third_le : (3⁻¹ : ENNReal) ≤ 2 / 3 := by
  rw [div_eq_mul_inv]
  calc (3⁻¹ : ENNReal) = 1 * 3⁻¹ := (one_mul _).symm
    _ ≤ 2 * 3⁻¹ := by gcongr; norm_num

theorem PB_eq_third (s : Set Bool) (h : PB s = 3⁻¹) : false ∈ s := by
  by_contra hf
  rw [PB_apply, if_neg hf, zero_add] at h
  split_ifs at h
  · exact ne13 h
  · exact third_ne0 h.symm

end OMA.W256

open MeasureTheory Classical in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289930.main) := by
  intro h
  let X : Bool → ℝ := fun b => if b then 1 else 2
  let Y : Bool → ℝ := fun b => if b then 2 else 1
  have hdom : ∀ x : ℝ, OMA.W256.PB {ω | x < X ω} ≤ OMA.W256.PB {ω | x < Y ω} := by
    intro x
    rw [OMA.W256.PB_apply, OMA.W256.PB_apply]
    simp only [Set.mem_ofPred_eq, X, Y, Bool.false_eq_true, if_false, if_true]
    by_cases h1 : x < 1
    · have h2 : x < 2 := by linarith
      simp [h1, h2]
    · by_cases h2 : x < 2
      · simp [h1, h2, OMA.W256.third_le]
      · simp [h1, h2]
  obtain ⟨N, hN, X', Y', Z, hX', hY', _, hmX, hmY, hc⟩ :=
    h Bool OMA.W256.PB X Y (measurable_of_finite _) (measurable_of_finite _)
      (by intro ω; cases ω <;> simp [X]) (by intro ω; cases ω <;> simp [Y]) hdom
  have hfN : false ∉ N := by
    intro hf
    rw [OMA.W256.PB_apply, if_pos hf] at hN
    have : (3⁻¹ : ENNReal) ≤ 0 := hN ▸ le_self_add
    exact OMA.W256.third_ne0 (le_antisymm this (zero_le))
  have hX2 : X' false = 2 := by
    have h1 : (OMA.W256.PB.map X') {2} = (OMA.W256.PB.map X) {2} := by rw [hmX]
    rw [Measure.map_apply hX' (measurableSet_singleton 2),
      Measure.map_apply (measurable_of_finite _) (measurableSet_singleton 2)] at h1
    have h2 : OMA.W256.PB (X ⁻¹' {2}) = 3⁻¹ := by
      rw [OMA.W256.PB_apply]; simp [X]
    rw [h2] at h1
    exact OMA.W256.PB_eq_third _ h1
  have hY1 : Y' false = 1 := by
    have h1 : (OMA.W256.PB.map Y') {1} = (OMA.W256.PB.map Y) {1} := by rw [hmY]
    rw [Measure.map_apply hY' (measurableSet_singleton 1),
      Measure.map_apply (measurable_of_finite _) (measurableSet_singleton 1)] at h1
    have h2 : OMA.W256.PB (Y ⁻¹' {1}) = 3⁻¹ := by
      rw [OMA.W256.PB_apply]; simp [Y]
    rw [h2] at h1
    exact OMA.W256.PB_eq_third _ h1
  obtain ⟨hz, he⟩ := hc false hfN
  rw [hX2, hY1] at he
  linarith
