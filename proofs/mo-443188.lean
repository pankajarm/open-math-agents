import OMAStatements.S_mo_443188
import Mathlib
-- Credit: @pankajarm

namespace OMA.X198w7D

open OMA.S_mo_443188

lemma mass (t : ℝ) (ht : 0 < t) : ∫ x : ℝ, heatKernel t x = 1 := by
  unfold heatKernel
  rw [MeasureTheory.integral_const_mul]
  have h1 : (fun x : ℝ => Real.exp (-x ^ 2 / (4 * t))) = fun x => Real.exp (-(1 / (4 * t)) * x ^ 2) := by
    funext x; congr 1; field_simp
  rw [h1, integral_gaussian]
  have h2 : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by field_simp
  rw [h2]
  have : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.2 (by positivity)
  exact inv_mul_cancel₀ this.ne'

lemma space (t y : ℝ) (ht : 0 < t) :
    HasDerivAt (heatKernel t) (heatKernel t y * (-y / (2 * t))) y := by
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / (4 * t)) (-(2 * y) / (4 * t)) y := by
    have := ((hasDerivAt_pow 2 y).neg).div_const (4 * t)
    refine (this : HasDerivAt (fun y : ℝ => -y ^ 2 / (4 * t)) _ y).congr_deriv ?_
    norm_num
  have h2 := (h1.exp).const_mul (Real.sqrt (4 * Real.pi * t))⁻¹
  refine (h2 : HasDerivAt (heatKernel t) _ y).congr_deriv ?_
  unfold heatKernel
  field_simp
  ring

lemma time (t x : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => heatKernel s x) (heatKernel t x * (x ^ 2 / (4 * t ^ 2) - 1 / (2 * t))) t := by
  have hp : 0 < 4 * Real.pi * t := by positivity
  have hS : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.2 hp
  have hSS : Real.sqrt (4 * Real.pi * t) ^ 2 = 4 * Real.pi * t := Real.sq_sqrt hp.le
  have h1 : HasDerivAt (fun s : ℝ => Real.sqrt (4 * Real.pi * s))
      (4 * Real.pi * 1 / (2 * Real.sqrt (4 * Real.pi * t))) t :=
    ((hasDerivAt_id t).const_mul (4 * Real.pi)).sqrt hp.ne'
  have h2 := h1.inv hS.ne'
  have h3 : HasDerivAt (fun s : ℝ => -x ^ 2 / (4 * s)) (-x ^ 2 * (-(4 * 1) / (4 * t) ^ 2)) t := by
    have := (((hasDerivAt_id t).const_mul 4).inv (by positivity)).const_mul (-x ^ 2)
    refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp [div_eq_mul_inv]
    · simp
  have h4 := h2.mul h3.exp
  refine (h4 : HasDerivAt (fun s => heatKernel s x) _ t).congr_deriv ?_
  unfold heatKernel
  simp only [Pi.inv_apply]
  generalize Real.sqrt (4 * Real.pi * t) = S at hS hSS ⊢
  field_simp
  linear_combination (4 * t) * hSS

theorem solD : type_of% @OMA.S_mo_443188.main := by
  refine ⟨mass, fun t ht x => ?_⟩
  have hd : deriv (heatKernel t) = fun y => heatKernel t y * (-y / (2 * t)) := by
    funext y; exact (space t y ht).deriv
  rw [hd, (time t x ht).deriv]
  have h5 : HasDerivAt (fun y => heatKernel t y * (-y / (2 * t)))
      (heatKernel t x * (-x / (2 * t)) * (-x / (2 * t)) + heatKernel t x * (-1 / (2 * t))) x := by
    have := (space t x ht).mul ((hasDerivAt_id x).neg.div_const (2 * t))
    refine (this : HasDerivAt (fun y => heatKernel t y * (-y / (2 * t))) _ x).congr_deriv ?_
    simp
  rw [h5.deriv]
  field_simp
  ring

end OMA.X198w7D

theorem OMA.solution : type_of% @OMA.S_mo_443188.main := OMA.X198w7D.solD
