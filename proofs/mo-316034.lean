import OMAStatements.S_mo_316034
import Mathlib

namespace OMA.W2692

open OMA.S_mo_316034

lemma ptolemy_sq (k₁ k₂ k₃ k₄ : Fin 3 → ℝ)
    (h1 : lorentz k₁ k₁ = 0) (h2 : lorentz k₂ k₂ = 0) (h3 : lorentz k₃ k₃ = 0)
    (h4 : lorentz k₄ k₄ = 0) :
    (lorentz k₁ k₂ * lorentz k₃ k₄ + lorentz k₁ k₄ * lorentz k₂ k₃ -
        lorentz k₁ k₃ * lorentz k₂ k₄) ^ 2 =
        4 * lorentz k₁ k₂ * lorentz k₃ k₄ * lorentz k₁ k₄ * lorentz k₂ k₃ := by
  set L11 := lorentz k₁ k₁ with e11
  set L22 := lorentz k₂ k₂ with e22
  set L33 := lorentz k₃ k₃ with e33
  set L44 := lorentz k₄ k₄ with e44
  set L12 := lorentz k₁ k₂ with e12
  set L13 := lorentz k₁ k₃ with e13
  set L14 := lorentz k₁ k₄ with e14
  set L23 := lorentz k₂ k₃ with e23
  set L24 := lorentz k₂ k₄ with e24
  set L34 := lorentz k₃ k₄ with e34
  linear_combination (norm := (simp only [e11, e22, e33, e44, e12, e13, e14, e23, e24, e34, lorentz]; ring1)) (-(L22*L33*L44 - L22*L34^2 - L23^2*L44 + 2*L23*L24*L34 - L24^2*L33)) * h1 + (-(-L13^2*L44 + 2*L13*L14*L34 - L14^2*L33)) * h2 + (-(-L12^2*L44 + 2*L12*L14*L24)) * h3 + (-(2*L12*L13*L23)) * h4

lemma scale_lam (u v : Fin 3 → ℝ) (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    lambdaLen (c • u) (d • v) = (Real.sqrt c * Real.sqrt d) * lambdaLen u v := by
  unfold lambdaLen
  have : lorentz (c • u) (d • v) = (c * d) * lorentz u v := by
    simp only [lorentz, Pi.smul_apply, smul_eq_mul]; ring
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_mul hc.le]

end OMA.W2692

open OMA.S_mo_316034 in
theorem OMA.solution : type_of% @OMA.S_mo_316034.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k₁ k₂ k₃ k₄ c₁ c₂ c₃ c₄ h1 h2 h3 h4
    unfold crossRatio
    rw [OMA.W2692.scale_lam _ _ _ _ h1 h2, OMA.W2692.scale_lam _ _ _ _ h3 h4,
      OMA.W2692.scale_lam _ _ _ _ h1 h4, OMA.W2692.scale_lam _ _ _ _ h2 h3]
    have hK : 0 < Real.sqrt c₁ * Real.sqrt c₂ * Real.sqrt c₃ * Real.sqrt c₄ := by positivity
    have e1 : Real.sqrt c₁ * Real.sqrt c₂ * lambdaLen k₁ k₂ * (Real.sqrt c₃ * Real.sqrt c₄ * lambdaLen k₃ k₄)
        = (Real.sqrt c₁ * Real.sqrt c₂ * Real.sqrt c₃ * Real.sqrt c₄) * (lambdaLen k₁ k₂ * lambdaLen k₃ k₄) := by ring
    have e2 : Real.sqrt c₁ * Real.sqrt c₄ * lambdaLen k₁ k₄ * (Real.sqrt c₂ * Real.sqrt c₃ * lambdaLen k₂ k₃)
        = (Real.sqrt c₁ * Real.sqrt c₂ * Real.sqrt c₃ * Real.sqrt c₄) * (lambdaLen k₁ k₄ * lambdaLen k₂ k₃) := by ring
    rw [e1, e2, mul_div_mul_left _ _ hK.ne']
  · intro k₁ k₂ k₃ k₄ h1 h2 h3 h4
    exact OMA.W2692.ptolemy_sq k₁ k₂ k₃ k₄ h1 h2 h3 h4
  · intro k₁ k₂ k₃ k₄ h1 h2 h3 h4 p12 p34 p14 p23 p13 p24
    have H := OMA.W2692.ptolemy_sq k₁ k₂ k₃ k₄ h1 h2 h3 h4
    unfold lambdaLen
    have hp : (Real.sqrt (lorentz k₁ k₂) * Real.sqrt (lorentz k₃ k₄)) ^ 2 = lorentz k₁ k₂ * lorentz k₃ k₄ := by
      rw [mul_pow, Real.sq_sqrt p12, Real.sq_sqrt p34]
    have hq : (Real.sqrt (lorentz k₁ k₄) * Real.sqrt (lorentz k₂ k₃)) ^ 2 = lorentz k₁ k₄ * lorentz k₂ k₃ := by
      rw [mul_pow, Real.sq_sqrt p14, Real.sq_sqrt p23]
    have hr : (Real.sqrt (lorentz k₁ k₃) * Real.sqrt (lorentz k₂ k₄)) ^ 2 = lorentz k₁ k₃ * lorentz k₂ k₄ := by
      rw [mul_pow, Real.sq_sqrt p13, Real.sq_sqrt p24]
    rw [neg_mul]
    generalize Real.sqrt (lorentz k₁ k₂) * Real.sqrt (lorentz k₃ k₄) = p at hp ⊢
    generalize Real.sqrt (lorentz k₁ k₄) * Real.sqrt (lorentz k₂ k₃) = q at hq ⊢
    generalize Real.sqrt (lorentz k₁ k₃) * Real.sqrt (lorentz k₂ k₄) = r at hr ⊢
    have E : (p + q - r) * (p - q + r) * (-p + q + r) * (p + q + r) =
        2 * p ^ 2 * q ^ 2 + 2 * q ^ 2 * r ^ 2 + 2 * r ^ 2 * p ^ 2 - (p ^ 2) ^ 2 - (q ^ 2) ^ 2 - (r ^ 2) ^ 2 := by ring
    linear_combination (2 * q ^ 2 + 2 * (lorentz k₁ k₃ * lorentz k₂ k₄) - p ^ 2 - (lorentz k₁ k₂ * lorentz k₃ k₄)) * hp + (2 * (lorentz k₁ k₂ * lorentz k₃ k₄) + 2 * r ^ 2 - q ^ 2 - (lorentz k₁ k₄ * lorentz k₂ k₃)) * hq + (2 * (lorentz k₁ k₄ * lorentz k₂ k₃) + 2 * p ^ 2 - r ^ 2 - (lorentz k₁ k₃ * lorentz k₂ k₄)) * hr - H
