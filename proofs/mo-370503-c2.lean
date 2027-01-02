import OMAStatements.S_mo_370503_c2
import Mathlib

namespace MO370503

open Complex OMA.S_mo_370503_c2

lemma hasDerivAt_cast (x : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := by
  simpa using (hasDerivAt_id x).ofReal_comp

lemma hasDerivAt_P (k x : ℝ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2 + (k : ℂ)) (2 * (x : ℂ)) x := by
  refine HasDerivAt.congr_deriv (((hasDerivAt_cast x).pow 2).add_const (k : ℂ)) ?_
  norm_num

lemma hasDerivAt_E (h k x : ℝ) :
    HasDerivAt (E h k) (I * ((x : ℂ) ^ 2 + k) / h * E h k x) x := by
  have h1 := ((hasDerivAt_cast x).pow 3).div_const 3
  have h2 := (hasDerivAt_cast x).const_mul (k : ℂ)
  have h3 := (((h1.add h2).const_mul I).div_const (h : ℂ)).cexp
  refine HasDerivAt.congr_deriv (f := E h k) h3 ?_
  simp only [E, Pi.add_apply, Pi.pow_apply]
  push_cast
  ring

lemma E_ne (h k x : ℝ) : E h k x ≠ 0 := exp_ne_zero _

lemma const_of_deriv {g : ℝ → ℂ} (hg : ∀ x, HasDerivAt g 0 x) : ∀ x, g x = g 0 := fun x =>
  is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv) x 0

lemma first_order {h k : ℝ} {y : ℝ → ℂ}
    (hy : ∀ x : ℝ, HasDerivAt y (I * ((x : ℂ) ^ 2 + k) / h * y x) x) :
    ∃ C : ℂ, ∀ x, y x = C * E h k x := by
  refine ⟨y 0 / E h k 0, fun x => ?_⟩
  have : y x / E h k x = y 0 / E h k 0 := const_of_deriv (g := fun x => y x / E h k x) (fun x => by
    refine ((hy x).div (hasDerivAt_E h k x) (E_ne h k x)).congr_deriv ?_
    rw [div_eq_zero_iff]; left; ring) x
  rw [← this, div_mul_cancel₀ _ (E_ne h k x)]

lemma hasDerivAt_int (h k x : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ t in (0 : ℝ)..x, E h k t) (E h k x) x := by
  have hc : Continuous (E h k) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_E h k x).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

end MO370503

open Complex OMA.S_mo_370503_c2 MO370503 in
theorem OMA.solution : type_of% @OMA.S_mo_370503_c2.main := by
  intro h k hh
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have hI : I * I = -1 := I_mul_I
  refine ⟨fun y => ⟨?_, ?_⟩, fun y => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hd, Y, -, he⟩
    refine first_order (h := h) (k := k) fun x => (hd x).hasDerivAt.congr_deriv ?_
    have := he x
    field_simp
    linear_combination (-I) * this + (h * deriv y x) * hI + 0 * hI
  · rintro ⟨C, hC⟩
    obtain rfl : y = fun x => C * E h k x := funext hC
    have hd : ∀ x, HasDerivAt (fun x => C * E h k x) _ x :=
      fun x => (hasDerivAt_E h k x).const_mul C
    have hcont : Continuous fun x : ℝ => (x : ℂ) * (C * E h k x) :=
      continuous_ofReal.mul (continuous_iff_continuousAt.2 fun x => (hd x).continuousAt)
    refine ⟨fun x => (hd x).differentiableAt, fun x => ∫ t in (0 : ℝ)..x, (t : ℂ) * (C * E h k t),
      fun x => ?_, fun x => ?_⟩
    · exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
        hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
    · rw [(hd x).deriv]
      field_simp
      push_cast
      linear_combination (C * E h k x * ((x : ℂ) ^ 2 + k)) * hI
  · rintro ⟨hd, Y, hY, he⟩
    have hD : ∀ x : ℝ, deriv y x = I * (((x : ℂ) ^ 2 + k) * y x - 2 * Y x) / h := by
      intro x
      have := he x
      push_cast at this
      field_simp
      linear_combination (-I) * this + (h * deriv y x) * hI
    have hD' : ∀ x : ℝ, HasDerivAt (deriv y) (I * ((x : ℂ) ^ 2 + k) / h * deriv y x) x := by
      intro x
      have h1 := ((((hasDerivAt_P k x).mul (hd x).hasDerivAt).sub
        ((hY x).const_mul 2)).const_mul I).div_const (h : ℂ)
      have h2 : deriv y = fun x : ℝ => I * (((x : ℂ) ^ 2 + k) * y x - 2 * Y x) / h := funext hD
      rw [h2]
      refine HasDerivAt.congr_deriv h1 ?_
      have h3 := hD x
      beta_reduce
      rw [← h3]
      ring
    obtain ⟨C, hC⟩ := first_order hD'
    refine ⟨y 0, C, fun x => ?_⟩
    have := const_of_deriv (g := fun x => y x - C * ∫ t in (0 : ℝ)..x, E h k t) (fun x =>
      ((hd x).hasDerivAt.sub ((hasDerivAt_int h k x).const_mul C)).congr_deriv
        (by rw [hC x, sub_self])) x
    simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at this
    rw [← this]; ring
  · rintro ⟨C₁, C₂, hC⟩
    obtain rfl : y = fun x => C₁ + C₂ * ∫ t in (0 : ℝ)..x, E h k t := funext hC
    have hd : ∀ x, HasDerivAt (fun x => C₁ + C₂ * ∫ t in (0 : ℝ)..x, E h k t) (C₂ * E h k x) x :=
      fun x => ((hasDerivAt_int h k x).const_mul C₂).const_add C₁
    refine ⟨fun x => (hd x).differentiableAt, fun x => (I * h * (C₂ * E h k x) +
      ((x : ℂ) ^ 2 + k) * (C₁ + C₂ * ∫ t in (0 : ℝ)..x, E h k t)) / 2, fun x => ?_, fun x => ?_⟩
    · refine ((((hasDerivAt_E h k x).const_mul C₂).const_mul (I * (h : ℂ))).add
        ((hasDerivAt_P k x).mul (hd x))).div_const 2 |>.congr_deriv ?_
      field_simp
      linear_combination (C₂ * E h k x * ((x : ℂ) ^ 2 + k)) * hI
    · rw [(hd x).deriv]
      push_cast
      ring
  · refine ⟨fun x => (hasDerivAt_cast x).differentiableAt,
      fun x => ((x : ℂ) ^ 3 + I * h) / 3, fun x => ?_, fun x => ?_⟩
    · refine (((hasDerivAt_cast x).pow 3).add_const (I * (h : ℂ))).div_const 3 |>.congr_deriv ?_
      push_cast
      ring
    · rw [(hasDerivAt_cast x).deriv]
      push_cast
      ring
