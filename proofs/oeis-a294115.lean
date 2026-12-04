import OMAStatements.S_oeis_a294115
import Mathlib

open PowerSeries

namespace OMA.W208

theorem subst_one' {a : ℚ⟦X⟧} (ha : HasSubst a) : (1 : ℚ⟦X⟧).subst a = 1 := by
  rw [← coe_substAlgHom ha, map_one]

theorem ccsub {a f : ℚ⟦X⟧} (ha : constantCoeff a = 0) (hf : constantCoeff f = 1) :
    constantCoeff (f.subst a) = 1 := by
  have hs : HasSubst a := HasSubst.of_constantCoeff_zero' ha
  have h1 : constantCoeff ((f - 1).subst a) = 0 :=
    constantCoeff_subst_eq_zero ha _ (by simp [hf])
  rw [subst_sub hs, subst_one' hs, map_sub, map_one, sub_eq_zero] at h1
  exact h1

theorem geom (a : ℚ) : mk (fun n => a ^ n) * (1 - C a * X) = 1 := by
  ext n
  rcases n with _ | n
  · simp
  · simp [mul_sub, pow_succ, ← mul_assoc, mul_comm]

theorem dlog (G : ℚ⟦X⟧) (hG : constantCoeff G = 1) :
    d⁄dX ℚ (logOf G) * G = d⁄dX ℚ G := by
  have hs : HasSubst (G - 1) := HasSubst.of_constantCoeff_zero' (by simp [hG])
  rw [logOf_eq, derivative_subst hs, deriv_log]
  have h1 : (mk fun n => algebraMap ℚ ℚ ((-1 : ℚ) ^ n)) * (1 + X) = 1 := by
    have := geom (-1)
    simp only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add] at this
    simpa using this
  have h2 := congrArg (fun f => f.subst (G - 1)) h1
  simp only [← coe_substAlgHom hs, map_mul, map_add, map_one] at h2
  rw [coe_substAlgHom hs, subst_X hs] at h2
  rw [add_sub_cancel] at h2
  have hd : d⁄dX ℚ (G - 1) = d⁄dX ℚ G := by simp
  rw [hd, mul_right_comm, h2, one_mul]

theorem ode0 (V : ℚ⟦X⟧) (c : ℚ) (h0 : constantCoeff V = 0)
    (h : d⁄dX ℚ V * (1 + C c * X) = C c * V) : V = 0 := by
  have key : ∀ n, coeff n V = 0 := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have e := congrArg (coeff n) h
      rw [show d⁄dX ℚ V * (1 + C c * X) = d⁄dX ℚ V + C c * (d⁄dX ℚ V * X) by ring,
        map_add, coeff_C_mul, coeff_C_mul, coeff_derivative, ih] at e
      have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
      rcases n with _ | n
      · rw [coeff_zero_mul_X] at e
        simpa using e
      · rw [coeff_succ_mul_X, coeff_derivative, ih] at e
        simp at e
        rcases e with e | e
        · exact e
        · exact absurd e (by push_cast at hn ⊢; exact hn)
  ext n; simp [key n]

theorem aux : ∀ (m : ℕ) (G R : ℚ⟦X⟧), G = 1 + X * G ^ m → constantCoeff R = 0 →
    (logOf G).subst R = X →
    (exp ℚ).subst (mk fun n => if n = 0 then 0 else ((n-1).factorial : ℚ) * coeff n R) *
      (1 + C ((m : ℚ) - 1) * X) = 1 + C (m : ℚ) * X := by
  intro m G R hG hR hsub
  have hRs : HasSubst R := HasSubst.of_constantCoeff_zero' hR
  have hG0 : constantCoeff G = 1 := by rw [hG]; simp
  have hF0 : constantCoeff (G.subst R) = 1 := ccsub hR hG0
  have hdF : d⁄dX ℚ (G.subst R) = G.subst R := by
    have e1 := congrArg (d⁄dX ℚ) hsub
    rw [derivative_subst hRs, derivative_X] at e1
    have e2 := congrArg (fun f => f.subst R) (dlog G hG0)
    rw [subst_mul hRs] at e2
    rw [derivative_subst hRs, ← e2]
    calc _ = ((d⁄dX ℚ (logOf G)).subst R * d⁄dX ℚ R) * G.subst R := by ring
      _ = _ := by rw [e1, one_mul]
  have hFe : G.subst R = exp ℚ := exp_unique_of_derivative_eq_self hdF hF0
  have hrel : exp ℚ = 1 + R * exp ℚ ^ m := by
    have e := congrArg (fun f => f.subst R) hG
    rw [← coe_substAlgHom hRs, map_add, map_one, map_mul, map_pow, coe_substAlgHom hRs,
      subst_X hRs, hFe] at e
    exact e
  have hR' : R = rescale (1 - (m : ℚ)) (exp ℚ) - rescale (-(m : ℚ)) (exp ℚ) := by
    have hu : IsUnit (exp ℚ ^ m) := (isUnit_exp ℚ).pow m
    apply hu.mul_left_inj.mp
    rw [sub_mul, exp_pow_eq_rescale_exp, exp_mul_exp_eq_exp_add, exp_mul_exp_eq_exp_add,
      sub_add_cancel, neg_add_cancel, rescale_one, rescale_zero, ← exp_pow_eq_rescale_exp]
    simp only [RingHom.id_apply, RingHom.comp_apply, constantCoeff_exp, map_one]
    linear_combination (-1 : ℚ⟦X⟧) * hrel
  set W : ℚ⟦X⟧ := mk fun n => if n = 0 then 0 else ((n-1).factorial : ℚ) * coeff n R with hWdef
  set a : ℚ := 1 - (m : ℚ) with ha
  set b : ℚ := -(m : ℚ) with hb
  have hdW : d⁄dX ℚ W = C a * mk (fun n => a ^ n) - C b * mk (fun n => b ^ n) := by
    ext n
    rw [coeff_derivative, hWdef, coeff_mk, if_neg (Nat.succ_ne_zero n), hR', map_sub,
      coeff_rescale, coeff_rescale, coeff_exp, map_sub, coeff_C_mul, coeff_C_mul, coeff_mk,
      coeff_mk, Nat.add_sub_cancel, Nat.factorial_succ]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    push_cast
    have : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  have hD : d⁄dX ℚ W * ((1 - C a * X) * (1 - C b * X)) = 1 := by
    have g1 := geom a
    have g2 := geom b
    have hab : C a - C b = (1 : ℚ⟦X⟧) := by rw [← map_sub, ha, hb]; simp
    rw [hdW]
    linear_combination (C a * (1 - C b * X)) * g1 - (C b * (1 - C a * X)) * g2 + hab
  have hW0 : constantCoeff W = 0 := by
    rw [hWdef, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, if_pos rfl]
  have hWs : HasSubst W := HasSubst.of_constantCoeff_zero' hW0
  have hP0 : constantCoeff ((exp ℚ).subst W) = 1 := ccsub hW0 constantCoeff_exp
  have hdP : d⁄dX ℚ ((exp ℚ).subst W) = (exp ℚ).subst W * d⁄dX ℚ W := by
    rw [derivative_subst hWs, derivative_exp]
  have hA : (1 + C ((m : ℚ) - 1) * X : ℚ⟦X⟧) = 1 - C a * X := by
    rw [ha, map_sub, map_sub, map_one]; ring
  have hB : (1 + C (m : ℚ) * X : ℚ⟦X⟧) = 1 - C b * X := by
    rw [hb, map_neg]; ring
  rw [hA, hB]
  set P := (exp ℚ).subst W
  have hV := ode0 (P * (1 - C a * X) - (1 - C b * X)) (-b) (by simp [hP0]) (by
    have hd1 : d⁄dX ℚ (P * (1 - C a * X) - (1 - C b * X)) =
        d⁄dX ℚ P * (1 - C a * X) - P * C a + C b := by
      simp only [map_sub, Derivation.leibniz, derivative_one, derivative_C,
        derivative_X, smul_eq_mul]
      simp
      ring
    rw [hd1, hdP]
    simp only [map_neg]
    have hab : C a - C b = (1 : ℚ⟦X⟧) := by rw [← map_sub, ha, hb]; simp
    linear_combination P * hD - P * hab)
  exact sub_eq_zero.mp hV

end OMA.W208

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a294115.main := OMA.W208.aux
