import OMAStatements.S_mo_440960
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem OMA.rect_eq_440960 {X : Type} (m : MeasurableSpace X) [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (hm : m ≤ m₀) (A B : Set X)
    (hA : MeasurableSet A) :
    OMA.S_mo_440960.condCouplingRect m μ A B =
      ∫ x, (μ[A.indicator (fun _ => (1 : ℝ)) | m] * μ[B.indicator (fun _ => (1 : ℝ)) | m]) x ∂μ := by
  unfold OMA.S_mo_440960.condCouplingRect
  set g := μ[B.indicator (fun _ => (1 : ℝ)) | m]
  set f := A.indicator (fun _ => (1 : ℝ))
  have hfi : Integrable f μ := (integrable_const (1 : ℝ)).indicator hA
  have heq : A.indicator g = f * g := by
    funext x
    by_cases hx : x ∈ A <;> simp [f, hx]
  have hfg : Integrable (f * g) μ := by
    rw [← heq]; exact integrable_condExp.indicator hA
  rw [← integral_indicator hA, heq, ← integral_condExp hm]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hfg hfi)

theorem OMA.solution : type_of% @OMA.S_mo_440960.main := by
  intro X m m₀ μ _ hm A B hA hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_440960.condCouplingRect
    rw [Set.indicator_univ, condExp_const hm, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def]
  · unfold OMA.S_mo_440960.condCouplingRect
    rw [Measure.restrict_univ, integral_condExp hm, integral_indicator hB, setIntegral_const,
      smul_eq_mul, mul_one, measureReal_def]
  · intro hAm
    unfold OMA.S_mo_440960.condCouplingRect
    rw [setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator hB) hAm,
      integral_indicator hB, Measure.restrict_restrict hB, setIntegral_const, smul_eq_mul,
      mul_one, measureReal_def, Set.inter_comm]
  · rw [OMA.rect_eq_440960 m μ hm A B hA, OMA.rect_eq_440960 m μ hm B A hB, mul_comm]
