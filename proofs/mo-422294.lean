import OMAStatements.S_mo_422294
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_422294.X

open Complex

theorem wconst (V : ℝ → ℂ) (E : ℂ) (u v : ℝ → ℂ)
    (hu : ∀ x : ℝ, DifferentiableAt ℝ u x) (hv : ∀ x : ℝ, DifferentiableAt ℝ v x)
    (hu2 : ∀ x : ℝ, HasDerivAt (deriv u) ((V x - E) * u x) x)
    (hv2 : ∀ x : ℝ, HasDerivAt (deriv v) ((V x - E) * v x) x) (x y : ℝ) :
    wronskian u v x = wronskian u v y := by
  have hd : ∀ z, HasDerivAt (wronskian u v) 0 z := by
    intro z
    have h := ((hu z).hasDerivAt.mul (hv2 z)).sub ((hu2 z).mul (hv z).hasDerivAt)
    have e : deriv u z * deriv v z + u z * ((V z - E) * v z) -
        ((V z - E) * u z * v z + deriv u z * deriv v z) = 0 := by ring
    rw [e] at h
    exact h
  have := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv)
  exact this x y

theorem hexp (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (c * (y : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).const_mul c
  simpa [mul_comm] using h1.cexp

theorem hexpn (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (-(c * (y : ℂ)))) (-c * Complex.exp (-(c * (x : ℂ)))) x := by
  have := hexp (-c) x
  simp only [neg_mul] at this
  convert this using 1
  ring

theorem psi1d (k : ℝ) (R : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) +
        R * Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))))
      (Complex.I * k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) +
        R * (-(Complex.I * k) * Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))))) x :=
  (hexp _ x).add ((hexpn _ x).const_mul R)

theorem psi1dd (k : ℝ) (R : ℂ) (w : ℂ) (hw : -((k : ℂ) ^ 2) = w) (x : ℝ) :
    HasDerivAt (deriv (fun x : ℝ => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) +
        R * Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ)))))
      (w * (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) +
        R * Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))))) x := by
  have hf : deriv (fun x : ℝ => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) +
        R * Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ)))) = fun x : ℝ =>
      Complex.I * k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) +
        R * (-(Complex.I * k) * Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ)))) := by
    funext x; exact (psi1d k R x).deriv
  rw [hf]
  have h := ((hexp (Complex.I * k) x).const_mul (Complex.I * k)).add
    (((hexpn (Complex.I * k) x).const_mul (-(Complex.I * k))).const_mul R)
  refine h.congr_deriv ?_
  rw [← hw]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem psi2d (k : ℝ) (T : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => T * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
      (T * (Complex.I * k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))) x :=
  (hexp _ x).const_mul T

theorem psi2dd (k : ℝ) (T : ℂ) (w : ℂ) (hw : -((k : ℂ) ^ 2) = w) (x : ℝ) :
    HasDerivAt (deriv (fun x : ℝ => T * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))))
      (w * (T * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))) x := by
  have hf : deriv (fun x : ℝ => T * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) = fun x : ℝ =>
      T * (Complex.I * k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
    funext x; exact (psi2d k T x).deriv
  rw [hf]
  have h := ((hexp (Complex.I * k) x).const_mul (Complex.I * k)).const_mul T
  refine h.congr_deriv ?_
  rw [← hw]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem part2 (V₀ E : ℝ) (hE : 0 < E) (hV : V₀ < E) :
    let k₁ : ℝ := Real.sqrt E
    let k₂ : ℝ := Real.sqrt (E - V₀)
    let R : ℝ := (k₁ - k₂) / (k₁ + k₂)
    let T : ℝ := (2 * k₁) / (k₁ + k₂)
    let ψ₁ : ℝ → ℂ := fun x =>
      Complex.exp (Complex.I * (k₁ : ℂ) * (x : ℂ)) +
      (R : ℂ) * Complex.exp (-(Complex.I * (k₁ : ℂ) * (x : ℂ)))
    let ψ₂ : ℝ → ℂ := fun x =>
      (T : ℂ) * Complex.exp (Complex.I * (k₂ : ℂ) * (x : ℂ))
    (∀ x : ℝ, HasDerivAt (deriv ψ₁) (-(E : ℂ) * ψ₁ x) x) ∧
    (∀ x : ℝ, HasDerivAt (deriv ψ₂) (((V₀ : ℂ) - (E : ℂ)) * ψ₂ x) x) ∧
    ψ₁ 0 = ψ₂ 0 ∧
    deriv ψ₁ 0 = deriv ψ₂ 0 ∧
    R ^ 2 + (k₂ / k₁) * T ^ 2 = 1 := by
  intro k₁ k₂ R T ψ₁ ψ₂
  have hk1 : 0 < k₁ := Real.sqrt_pos.mpr hE
  have hk2 : 0 < k₂ := Real.sqrt_pos.mpr (by linarith)
  have sk1 : k₁ ^ 2 = E := Real.sq_sqrt hE.le
  have sk2 : k₂ ^ 2 = E - V₀ := Real.sq_sqrt (by linarith)
  have hs : k₁ + k₂ ≠ 0 := by positivity
  have hsC : (k₁ : ℂ) + k₂ ≠ 0 := by exact_mod_cast hs
  refine ⟨psi1dd k₁ R _ ?_, psi2dd k₂ T _ ?_, ?_, ?_, ?_⟩
  · rw [← sk1]; push_cast; ring
  · rw [show (V₀ : ℂ) - E = ((V₀ - E : ℝ) : ℂ) by push_cast; ring,
      show V₀ - E = -(k₂ ^ 2) by linarith]
    push_cast; ring
  · show Complex.exp (Complex.I * (k₁ : ℂ) * ((0:ℝ) : ℂ)) +
      (R : ℂ) * Complex.exp (-(Complex.I * (k₁ : ℂ) * ((0:ℝ) : ℂ))) =
      (T : ℂ) * Complex.exp (Complex.I * (k₂ : ℂ) * ((0:ℝ) : ℂ))
    simp only [R, T, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
    push_cast
    field_simp
    ring
  · rw [(psi1d k₁ R 0).deriv, (psi2d k₂ T 0).deriv]
    simp only [R, T, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
    push_cast
    field_simp
    ring
  · simp only [R, T]
    field_simp
    nlinarith [sk1, sk2]

end OMA.S_mo_422294.X

theorem OMA.solution : type_of% @OMA.S_mo_422294.main :=
  ⟨OMA.S_mo_422294.X.wconst, OMA.S_mo_422294.X.part2⟩
