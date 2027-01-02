import OMAStatements.S_mo_135526_c2
import Mathlib

open OMA.S_mo_135526_c2

namespace Z6Fermi135526

private lemma sqrt_mul_sqrt {E : ℝ} (hE : 0 ≤ E) : Real.sqrt E * Real.sqrt E = E := by
  have hsq : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE
  linear_combination hsq

private lemma rescaled_radius {E : ℝ} (hE : 0 ≤ E) (u : ℝ) :
    fibreRadius E (2 * Real.sqrt E * u) = Real.sqrt E * Real.sqrt (1 - u ^ 2) := by
  have hs : Real.sqrt E * Real.sqrt E = E := sqrt_mul_sqrt hE
  have h : E - (2 * Real.sqrt E * u) ^ 2 / 4 = E * (1 - u ^ 2) := by nlinarith [hs]
  simp only [fibreRadius, h, Real.sqrt_mul hE]

private lemma fibre_set {E x : ℝ} (hx : x ^ 2 / 4 ≤ E) :
    {p : ℝ | p ^ 2 + x ^ 2 / 4 ≤ E} = Set.Icc (-fibreRadius E x) (fibreRadius E x) := by
  have h0 : (0 : ℝ) ≤ E - x ^ 2 / 4 := by linarith
  have hsq : Real.sqrt (E - x ^ 2 / 4) ^ 2 = E - x ^ 2 / 4 := Real.sq_sqrt h0
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, fibreRadius]
  constructor
  · intro h
    have hp : p ^ 2 ≤ E - x ^ 2 / 4 := by linarith
    have habs : |p| ≤ Real.sqrt (E - x ^ 2 / 4) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hp
    exact abs_le.mp habs
  · rintro ⟨h1, h2⟩
    have key : 0 ≤ (Real.sqrt (E - x ^ 2 / 4) - p) * (Real.sqrt (E - x ^ 2 / 4) + p) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [key, hsq]

private lemma rescaled_integral {E : ℝ} (hE : 0 ≤ E) :
    (∫ u in (-1 : ℝ)..1, 2 * fibreRadius E (2 * Real.sqrt E * u))
      = Real.sqrt E * Real.pi := by
  have hfun : (fun u : ℝ => 2 * fibreRadius E (2 * Real.sqrt E * u))
      = fun u : ℝ => (2 * Real.sqrt E) * Real.sqrt (1 - u ^ 2) := by
    funext u
    rw [rescaled_radius hE u]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
  ring

private lemma area_eq {E : ℝ} (hE : 0 < E) :
    (∫ x in (-(2 * Real.sqrt E))..(2 * Real.sqrt E), 2 * fibreRadius E x)
      = 2 * Real.pi * E := by
  have hE0 : (0 : ℝ) ≤ E := le_of_lt hE
  have hs : Real.sqrt E * Real.sqrt E = E := sqrt_mul_sqrt hE0
  have hsmul := intervalIntegral.smul_integral_comp_mul_left
      (a := (-1 : ℝ)) (b := (1 : ℝ)) (fun x : ℝ => 2 * fibreRadius E x) (2 * Real.sqrt E)
  have e1 : (2 * Real.sqrt E) * (-1 : ℝ) = -(2 * Real.sqrt E) := by ring
  have e2 : (2 * Real.sqrt E) * (1 : ℝ) = 2 * Real.sqrt E := by ring
  rw [e1, e2] at hsmul
  rw [← hsmul, rescaled_integral hE0, smul_eq_mul]
  have : (2 * Real.sqrt E) * (Real.sqrt E * Real.pi)
      = 2 * (Real.sqrt E * Real.sqrt E) * Real.pi := by ring
  rw [this, hs]
  ring

private lemma density_eq {E : ℝ} (hE : 0 < E) (u : ℝ) :
    2 * Real.sqrt E * (2 * fibreRadius E (2 * Real.sqrt E * u)) / (2 * Real.pi * E)
      = semicircle u := by
  have hE0 : (0 : ℝ) ≤ E := le_of_lt hE
  have hs : Real.sqrt E * Real.sqrt E = E := sqrt_mul_sqrt hE0
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden : (2 * Real.pi * E) ≠ 0 := by positivity
  rw [rescaled_radius hE0 u, semicircle]
  have hnum : 2 * Real.sqrt E * (2 * (Real.sqrt E * Real.sqrt (1 - u ^ 2)))
      = 4 * E * Real.sqrt (1 - u ^ 2) := by
    have h : 2 * Real.sqrt E * (2 * (Real.sqrt E * Real.sqrt (1 - u ^ 2)))
        = 4 * (Real.sqrt E * Real.sqrt E) * Real.sqrt (1 - u ^ 2) := by ring
    rw [h, hs]
  rw [hnum, div_eq_iff hden]
  field_simp
  ring

private lemma semicircle_total : (∫ u in (-1 : ℝ)..1, semicircle u) = 1 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfun : (fun u : ℝ => semicircle u)
      = fun u : ℝ => (2 / Real.pi) * Real.sqrt (1 - u ^ 2) := by
    funext u
    rw [semicircle]
  rw [hfun, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
  field_simp

end Z6Fermi135526

theorem OMA.solution : type_of% @OMA.S_mo_135526_c2.main := by
  intro E hE
  exact ⟨fun x hx => Z6Fermi135526.fibre_set hx, Z6Fermi135526.area_eq hE,
    fun u => Z6Fermi135526.density_eq hE u, Z6Fermi135526.semicircle_total⟩
