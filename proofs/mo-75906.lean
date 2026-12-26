import OMAStatements.S_mo_75906
import Mathlib

namespace OMA_H_S
open MeasureTheory Finset Set OMA.S_mo_75906
open scoped ENNReal NNReal

lemma dens_meas {X : Type*} [MeasurableSpace X] {m : ℕ} (B : Fin m → Set X)
    (hB : ∀ j, MeasurableSet (B j)) (a : Fin m → ℝ≥0) :
    Measurable (fun x => (density B a x : ℝ≥0∞)) := by
  have : (fun x => (density B a x : ℝ≥0∞)) = fun x => ∑ j, (B j).indicator (fun _ => (a j : ℝ≥0∞)) x := by
    funext x
    unfold density
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : x ∈ B j <;> simp [h]
  rw [this]
  exact Finset.measurable_sum _ (fun j _ => measurable_const.indicator (hB j))

lemma cover_le {X : Type*} {m : ℕ} (B : Fin m → Set X) (a : Fin m → ℝ≥0) (C : Set X)
    (x : X) (hx : x ∈ C) : cover B a C ≤ density B a x := by
  unfold cover density
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases h : C ⊆ B j
  · simp [h, hx, h hx]
  · simp [h]

end OMA_H_S

open scoped ENNReal NNReal
open MeasureTheory Finset Set OMA.S_mo_75906 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_75906.main := by
  intro X _ μ m B hB a C hC
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have h := cover_le B a C x hx
    rcases eq_or_ne (density B a x) 0 with h0 | h0
    · simp [h0]
    · rw [div_le_one (pos_iff_ne_zero.2 h0)]; exact h
  · intro A hA
    rw [withDensity_apply _ hA]
    have : ∀ x, (density B a x : ℝ≥0∞) = ∑ j, (B j).indicator (fun _ => (a j : ℝ≥0∞)) x := by
      intro x
      unfold density
      push_cast
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases h : x ∈ B j <;> simp [h]
    simp_rw [this]
    rw [lintegral_finset_sum _ (fun j _ => measurable_const.indicator (hB j))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [lintegral_indicator (hB j), setLIntegral_const, Measure.restrict_apply (hB j),
      Set.inter_comm]
  · intro A hA
    have hd := dens_meas B hB a
    rw [restrict_withDensity (hA.inter hC)]
    have hg : Measurable (fun x => ((cover B a C / density B a x : ℝ≥0) : ℝ≥0∞)) := by
      have : Measurable (fun x => density B a x) := by
        have h2 : Measurable (fun x => (density B a x : ℝ≥0∞)) := hd
        exact measurable_coe_nnreal_ennreal_iff.1 h2
      exact measurable_coe_nnreal_ennreal_iff.2 (measurable_const.div this)
    rw [lintegral_withDensity_eq_lintegral_mul _ hd hg]
    have : ∀ x ∈ A ∩ C, ((fun x => (density B a x : ℝ≥0∞)) * fun x => ((cover B a C / density B a x : ℝ≥0) : ℝ≥0∞)) x = (cover B a C : ℝ≥0∞) := by
      intro x hx
      have h := cover_le B a C x hx.2
      simp only [Pi.mul_apply]
      rcases eq_or_ne (density B a x) 0 with h0 | h0
      · rw [h0] at h
        have : cover B a C = 0 := le_antisymm h zero_le
        simp [h0, this]
      · rw [← ENNReal.coe_mul]
        congr 1
        rw [mul_comm, div_mul_cancel₀ _ h0]
    rw [setLIntegral_congr_fun (hA.inter hC) this, setLIntegral_const]
