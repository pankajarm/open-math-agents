import OMAStatements.S_mo_191179_c2
import Mathlib

namespace QuadPDE
open OMA.S_mo_191179_c2

private lemma h_dx (p q r y : ℝ) : deriv (fun t => quad p q r t y) = fun s => 2 * p * s + 2 * q * y := by
  funext s
  have : HasDerivAt (fun t => quad p q r t y) (p * (2 * s) + 2 * q * y) s := by
    have h1 := ((hasDerivAt_pow 2 s).const_mul p).add (((hasDerivAt_id s).const_mul (2 * q)).mul_const y)
    have h2 := h1.add_const (r * y ^ 2)
    refine (h2.congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [quad]
  rw [this.deriv]; ring

private lemma h_dy (p q r x : ℝ) : deriv (fun t => quad p q r x t) = fun s => 2 * q * x + 2 * r * s := by
  funext s
  have : HasDerivAt (fun t => quad p q r x t) (2 * q * x + r * (2 * s)) s := by
    have h1 := ((hasDerivAt_id s).const_mul (2 * q * x)).add ((hasDerivAt_pow 2 s).const_mul r)
    have h2 := h1.const_add (p * x ^ 2)
    refine (h2.congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [quad]; ring
  rw [this.deriv]; ring

private lemma L_eq (A B C p q r x y : ℝ) :
    A * dxx (quad p q r) x y + 2 * B * dxy (quad p q r) x y + C * dyy (quad p q r) x y =
      2 * (A * p + 2 * B * q + C * r) := by
  have e1 : dxx (quad p q r) x y = 2 * p := by
    unfold dxx; rw [h_dx]
    have := ((hasDerivAt_id x).const_mul (2 * p)).add_const (2 * q * y)
    rw [show (fun s => 2 * p * s + 2 * q * y) = fun s => 2 * p * id s + 2 * q * y from rfl, this.deriv]
    ring
  have e2 : dxy (quad p q r) x y = 2 * q := by
    unfold dxy
    have : (fun t => deriv (fun s => quad p q r s t) x) = fun t => 2 * p * x + 2 * q * id t := by
      funext t; rw [h_dx]; rfl
    rw [this, (((hasDerivAt_id y).const_mul (2 * q)).const_add (2 * p * x)).deriv]
    ring
  have e3 : dyy (quad p q r) x y = 2 * r := by
    unfold dyy; rw [h_dy]
    have := ((hasDerivAt_id y).const_mul (2 * r)).const_add (2 * q * x)
    rw [show (fun s => 2 * q * x + 2 * r * s) = fun s => 2 * q * x + 2 * r * id s from rfl, this.deriv]
    ring
  rw [e1, e2, e3]; ring

end QuadPDE

open QuadPDE OMA.S_mo_191179_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_191179_c2.main := by
  intro A B C
  refine ⟨fun p q r => ?_, ?_, fun p q r hne => ⟨?_, ?_⟩⟩
  · simp only [L_eq]
    constructor
    · intro h; have := h 0 0; linarith
    · intro h x y; rw [h]; ring
  · by_cases h : A = 0 ∧ C = 0
    · refine ⟨1, 0, 0, by simp, by rw [h.1]; ring⟩
    · refine ⟨C, 0, -A, fun h' => h ?_, by ring⟩
      simp only [Prod.mk.injEq] at h'
      exact ⟨by linarith [h'.2.2], h'.1⟩
  · unfold quad; fun_prop
  · rintro ⟨a, b, c, h⟩
    have h0 := h 0 0
    have h1 := h 1 0
    have h2 := h (-1) 0
    have h3 := h 0 1
    have h4 := h 0 (-1)
    have h5 := h 1 1
    simp only [quad] at h0 h1 h2 h3 h4 h5
    apply hne
    simp only [Prod.mk.injEq]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
