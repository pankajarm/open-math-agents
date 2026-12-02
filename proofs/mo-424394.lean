import OMAStatements.S_mo_424394
import Mathlib

namespace OMA.W226

open PowerSeries OMA.S_mo_424394

/-- coefficientwise derivative -/
noncomputable def dp (k : ℕ) (g : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => MvPolynomial.pderiv k (PowerSeries.coeff n g)

theorem dp_mul (k : ℕ) (a b : PowerSeries R) : dp k (a * b) = dp k a * b + a * dp k b := by
  refine PowerSeries.ext fun n => ?_
  simp only [dp, coeff_mk, coeff_mul, map_sum, Derivation.leibniz, smul_eq_mul, map_add,
    Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem dp_deriv (k : ℕ) (a : PowerSeries R) :
    dp k (derivative R a) = derivative R (dp k a) := by
  refine PowerSeries.ext fun n => ?_
  simp [dp, coeff_derivative, Derivation.leibniz, mul_comm]

theorem geom_mul : (PowerSeries.mk fun n ↦ algebraMap ℚ R ((-1 : ℚ) ^ n)) * (1 + X) = 1 := by
  ext n
  rw [mul_add, mul_one, map_add]
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_succ_mul_X]
    simp [coeff_one, pow_succ]

theorem f_const : constantCoeff f = 1 := by
  simp [f, mom]

theorem hL : f * derivative R (logOf f) = derivative R f := by
  have hs : HasSubst (f - 1) := HasSubst.of_constantCoeff_zero' (by simp [f_const])
  rw [logOf_eq, derivative_subst hs, deriv_log]
  have h := congrArg (PowerSeries.subst (f - 1)) geom_mul
  rw [← coe_substAlgHom hs, map_mul, map_add, map_one, coe_substAlgHom hs, subst_X hs] at h
  simp only [add_sub_cancel] at h
  rw [map_sub, derivative_one, sub_zero]
  linear_combination (derivative R f) * h

theorem key (k : ℕ) :
    dp k (logOf f) = dp k f * invOfUnit f 1 := by
  have h1 : f * invOfUnit f 1 = 1 := mul_invOfUnit f 1 (by simp [f_const])
  have h2 := hL
  have h3 := congrArg (dp k) hL
  rw [dp_mul, dp_deriv, dp_deriv] at h3
  have h4 := congrArg (derivative R) h1
  rw [Derivation.leibniz, derivative_one] at h4
  simp only [smul_eq_mul] at h4
  have canc : ∀ a b : PowerSeries R, f * a = f * b → a = b := by
    intro a b hab
    have := congrArg (fun t => invOfUnit f 1 * t) hab
    simp only [← mul_assoc] at this
    rw [mul_comm (invOfUnit f 1) f, h1, one_mul, one_mul] at this
    exact this
  apply derivative.ext
  · apply canc
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    linear_combination h3 - (derivative R (dp k f)) * h1 - (dp k f) * h4
      - (dp k f) * (invOfUnit f 1) * h2 + (dp k f) * (derivative R (logOf f)) * h1
  · have c1 : constantCoeff (dp k (logOf f)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, dp, coeff_mk, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_logOf f_const, map_zero]
    have c2 : constantCoeff (dp k f) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, dp, coeff_mk, coeff_zero_eq_constantCoeff_apply,
        f_const]
      simp
    rw [c1, map_mul, c2, zero_mul]

theorem dp_f (k : ℕ) (hk : 1 ≤ k) :
    dp k f = PowerSeries.C (MvPolynomial.C (1 / (k.factorial : ℚ))) * X ^ k := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_C_mul, coeff_X_pow, dp, coeff_mk, f, coeff_mk, Derivation.leibniz]
  by_cases hn : n = k
  · subst hn
    have : n ≠ 0 := by omega
    simp [mom, this]
  · by_cases h0 : n = 0
    · subst h0; simp [mom]; intro h; omega
    · simp [mom, h0, hn]

end OMA.W226

theorem OMA.solution : type_of% @OMA.S_mo_424394.main := by
  intro n k hk
  have h1 : MvPolynomial.pderiv k (PowerSeries.coeff n (PowerSeries.logOf OMA.S_mo_424394.f))
      = PowerSeries.coeff n (OMA.W226.dp k (PowerSeries.logOf OMA.S_mo_424394.f)) := by
    simp [OMA.W226.dp]
  unfold OMA.S_mo_424394.cum OMA.S_mo_424394.p
  rw [Derivation.leibniz, h1, OMA.W226.key k, OMA.W226.dp_f k hk, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  simp only [smul_eq_mul, Derivation.map_natCast, mul_zero, add_zero]
  by_cases hkn : k ≤ n
  · rw [if_pos hkn]
    have hq : (n.factorial : ℚ) * (1 / (k.factorial : ℚ)) = (n.choose k : ℚ) * ((n - k).factorial : ℚ) := by
      have := Nat.choose_mul_factorial_mul_factorial hkn
      have hk0 : (k.factorial : ℚ) ≠ 0 := by positivity
      field_simp
      rw [← this]; push_cast; ring
    have hq2 := congrArg (MvPolynomial.C (σ := ℕ)) hq
    simp only [map_mul, map_natCast] at hq2
    linear_combination (PowerSeries.coeff (n - k) (PowerSeries.invOfUnit OMA.S_mo_424394.f 1)) * hq2
  · rw [if_neg hkn, Nat.choose_eq_zero_of_lt (by omega)]
    simp
