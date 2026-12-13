import OMAStatements.S_mo_319960
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem x5_real (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → |C| ≤ t / 2 * A + 1 / (2 * t) * B) : C ^ 2 ≤ A * B := by
  rcases eq_or_ne C 0 with hC | hC
  · subst hC; simp; positivity
  have hc : 0 < |C| := abs_pos.mpr hC
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · exfalso
    subst hA0
    have := h ((B + 1) / |C|) (by positivity)
    rw [mul_zero, zero_add] at this
    have e : 1 / (2 * ((B + 1) / |C|)) * B = |C| * B / (2 * (B + 1)) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)] at this
    nlinarith
  · have := h (|C| / A) (by positivity)
    have e : |C| / A / 2 * A + 1 / (2 * (|C| / A)) * B = |C| / 2 + A * B / (2 * |C|) := by
      field_simp
    rw [e] at this
    have h2 : |C| / 2 ≤ A * B / (2 * |C|) := by linarith
    rw [le_div_iff₀ (by positivity)] at h2
    have : C ^ 2 = |C| * |C| := by rw [← sq, sq_abs]
    nlinarith

theorem x5_pt {X : Type} [MeasurableSpace X] (μ : Measure X) (a b : X → ℝ)
    (ha : Integrable (fun y => (a y) ^ 2) μ) (hb : Integrable (fun y => (b y) ^ 2) μ) :
    (∫ y, a y * b y ∂μ) ^ 2 ≤ (∫ y, (a y) ^ 2 ∂μ) * (∫ y, (b y) ^ 2 ∂μ) := by
  apply x5_real
  · exact integral_nonneg (fun y => sq_nonneg _)
  · exact integral_nonneg (fun y => sq_nonneg _)
  intro t ht
  have hint : Integrable (fun y => t / 2 * (a y) ^ 2 + 1 / (2 * t) * (b y) ^ 2) μ :=
    (ha.const_mul _).add (hb.const_mul _)
  calc |∫ y, a y * b y ∂μ| ≤ ∫ y, |a y * b y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, (t / 2 * (a y) ^ 2 + 1 / (2 * t) * (b y) ^ 2) ∂μ := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun y => abs_nonneg _)
        · exact hint
        · refine Filter.Eventually.of_forall (fun y => ?_)
          have key : 2 * t * |a y * b y| ≤ t ^ 2 * (a y) ^ 2 + (b y) ^ 2 := by
            rw [abs_mul]
            have h1 : (t * |a y| - |b y|) ^ 2 ≥ 0 := sq_nonneg _
            have h2 : |a y| ^ 2 = (a y) ^ 2 := sq_abs _
            have h3 : |b y| ^ 2 = (b y) ^ 2 := sq_abs _
            nlinarith
          have e : t / 2 * (a y) ^ 2 + 1 / (2 * t) * (b y) ^ 2 =
              (t ^ 2 * (a y) ^ 2 + (b y) ^ 2) / (2 * t) := by
            field_simp
          show |a y * b y| ≤ t / 2 * (a y) ^ 2 + 1 / (2 * t) * (b y) ^ 2
          rw [e, le_div_iff₀ (by positivity)]
          linarith
    _ = t / 2 * (∫ y, (a y) ^ 2 ∂μ) + 1 / (2 * t) * (∫ y, (b y) ^ 2 ∂μ) := by
        rw [integral_add (ha.const_mul _) (hb.const_mul _), integral_const_mul, integral_const_mul]

theorem x5_all : ∀ (X : Type) [MeasurableSpace X] (μ : Measure X)
      (K : X → X → ℝ) (f : X → ℝ),
      (∀ x, AEStronglyMeasurable (K x) μ) →
      AEStronglyMeasurable f μ →
      (∀ x, Integrable (fun y => (K x y) ^ 2) μ) →
      Integrable (fun y => (f y) ^ 2) μ →
      Integrable (fun x => ∫ y, (K x y) ^ 2 ∂μ) μ →
      AEStronglyMeasurable (fun x => ∫ y, K x y * f y ∂μ) μ →
      Integrable (fun x => (∫ y, K x y * f y ∂μ) ^ 2) μ ∧
      ∫ x, (∫ y, K x y * f y ∂μ) ^ 2 ∂μ ≤
        (∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ) * (∫ y, (f y) ^ 2 ∂μ) := by
  intro X _ μ K f _ _ hK hf hKK hT
  have pt : ∀ x, (∫ y, K x y * f y ∂μ) ^ 2 ≤ (∫ y, (K x y) ^ 2 ∂μ) * (∫ y, (f y) ^ 2 ∂μ) :=
    fun x => x5_pt μ (K x) f (hK x) hf
  have hg : Integrable (fun x => (∫ y, (K x y) ^ 2 ∂μ) * (∫ y, (f y) ^ 2 ∂μ)) μ :=
    hKK.mul_const _
  have hI : Integrable (fun x => (∫ y, K x y * f y ∂μ) ^ 2) μ := by
    refine hg.mono' (hT.pow 2) (Filter.Eventually.of_forall (fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pt x
  refine ⟨hI, ?_⟩
  rw [← integral_mul_const]
  exact integral_mono hI hg pt

theorem OMA.solution : type_of% @OMA.S_mo_319960.main := x5_all
