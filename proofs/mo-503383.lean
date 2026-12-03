import OMAStatements.S_mo_503383
import Mathlib

theorem OMA.W206.main (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (X Y : A) :
    iteratedDeriv 2 (fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) *
        NormedSpace.exp ((-t) • X) * NormedSpace.exp ((-t) • Y)) 0 =
        (2 : ℝ) • (X * Y - Y * X) := by
  have hf : (fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) *
        NormedSpace.exp ((-t) • X) * NormedSpace.exp ((-t) • Y)) =
      fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) *
        NormedSpace.exp (t • (-X)) * NormedSpace.exp (t • (-Y)) := by
    funext t; rw [neg_smul, neg_smul, smul_neg, smul_neg]
  rw [hf]
  set a : ℝ → A := fun t => NormedSpace.exp (t • X) with ha
  set b : ℝ → A := fun t => NormedSpace.exp (t • Y) with hb
  set c : ℝ → A := fun t => NormedSpace.exp (t • (-X)) with hc
  set d : ℝ → A := fun t => NormedSpace.exp (t • (-Y)) with hd
  have da : ∀ t, HasDerivAt a (X * a t) t := fun t => hasDerivAt_exp_smul_const' X t
  have db : ∀ t, HasDerivAt b (Y * b t) t := fun t => hasDerivAt_exp_smul_const' Y t
  have dc : ∀ t, HasDerivAt c (-X * c t) t := fun t => hasDerivAt_exp_smul_const' (-X) t
  have dd : ∀ t, HasDerivAt d (-Y * d t) t := fun t => hasDerivAt_exp_smul_const' (-Y) t
  have h1 : ∀ t, HasDerivAt (fun t => a t * b t * c t * d t)
      (((X * a t * b t + a t * (Y * b t)) * c t + a t * b t * (-X * c t)) * d t
        + a t * b t * c t * (-Y * d t)) t := by
    intro t
    have := (((da t).fun_mul (db t)).fun_mul (dc t)).fun_mul (dd t)
    simpa [mul_assoc] using this
  have hD : deriv (fun t => a t * b t * c t * d t) = fun t =>
      ((X * a t * b t + a t * (Y * b t)) * c t + a t * b t * (-X * c t)) * d t
        + a t * b t * c t * (-Y * d t) := by
    funext t; exact (h1 t).deriv
  have h2 := (((((((da 0).const_mul X).fun_mul (db 0)).fun_add ((da 0).fun_mul ((db 0).const_mul Y))).fun_mul (dc 0)).fun_add
      (((da 0).fun_mul (db 0)).fun_mul ((dc 0).const_mul (-X)))).fun_mul (dd 0)).fun_add
      ((((da 0).fun_mul (db 0)).fun_mul (dc 0)).fun_mul ((dd 0).const_mul (-Y)))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hD]
  have e := h2.deriv
  simp only [mul_assoc] at e ⊢
  rw [e]
  simp only [ha, hb, hc, hd, zero_smul, NormedSpace.exp_zero, mul_one, one_mul]
  rw [two_smul]
  noncomm_ring

theorem OMA.solution : type_of% @OMA.S_mo_503383.main := fun A _ _ _ X Y => OMA.W206.main A X Y
