import OMAStatements.S_mo_186728
import Mathlib

open MeasureTheory
open scoped ENNReal

/-- A symmetric sign has mean zero and its distance from the mean is always one. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186728.main) := by
  intro claim
  let coin : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
  have : IsProbabilityMeasure coin := by
    constructor
    norm_num [coin, Measure.smul_apply, Measure.add_apply]
    simpa [div_eq_mul_inv] using ENNReal.add_halves 1
  let μ : Fin 1 → Measure Bool := fun _ => coin
  have (i : Fin 1) : IsProbabilityMeasure (μ i) := ‹IsProbabilityMeasure coin›
  let sign : Bool → ℝ := fun b => if b then 1 else -1
  let ev := MeasurableEquiv.funUnique (Fin 1) Bool
  let f : (Fin 1 → Bool) → ℝ := sign ∘ ev
  have hp : MeasurePreserving ev (Measure.pi μ) coin :=
    measurePreserving_funUnique coin (Fin 1)
  have hf : StronglyMeasurable f :=
    (Measurable.of_discrete.comp hp.measurable).stronglyMeasurable
  have hnorm (x : Fin 1 → Bool) : ‖f x‖ = 1 := by
    change ‖sign (ev x)‖ = 1
    cases ev x <;> norm_num [sign]
  have hbound (x : Fin 1 → Bool) (i : Fin 1) (y : Bool) :
      ‖f x - f (Function.update x i y)‖ ≤ 2 := by
    calc
      _ ≤ ‖f x‖ + ‖f (Function.update x i y)‖ := norm_sub_le _ _
      _ = 2 := by
        rw [hnorm, hnorm]
        norm_num
  have hmean : ∫ x, f x ∂(Measure.pi μ) = 0 := by
    change ∫ x, sign (ev x) ∂(Measure.pi μ) = 0
    rw [hp.integral_comp' sign]
    have hi (b : Bool) : Integrable sign (Measure.dirac b) := integrable_dirac (by simp)
    dsimp only [coin]
    rw [integral_smul_measure, integral_add_measure (hi false) (hi true)]
    simp [integral_dirac, sign]
  have hwhole : {x | (1 / 2 : ℝ) < ‖f x - ∫ z, f z ∂(Measure.pi μ)‖} = Set.univ := by
    ext x
    simp [hmean, hnorm]
    norm_num
  have h := claim 1 Bool μ (fun _ => inferInstance) ℝ f (fun _ => 2) hf hbound
    (1 / 2) (by norm_num)
  rw [hwhole, measure_univ] at h
  have hexp : Real.exp (-2 * (1 / 2 : ℝ) ^ 2 / ∑ _ : Fin 1, (2 : ℝ) ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by norm_num [Fin.sum_univ_one])
  exact (not_le_of_gt (by
    simpa using ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.2 hexp)) h
