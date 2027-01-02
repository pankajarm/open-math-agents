import OMAStatements.S_oeis_a013302_c2

/-! Proof of oeis-a013302-c2. Part (i) is the proof on upstream main by @hafidh561 (PR #42410),
copied with renamed namespaces: the factorial-scaled coefficients of `(1-X)^(-1/2)` are odd double
factorial squares, and multiplication by `1-X/2` gives a closed form from which both recurrences
follow. Part (iii): `F = cosh(f)` and `H = sinh(f)` at `f = log(1+X) - arctanh(X)` satisfy
`(1-X^2) F' = -X H`, `(1-X^2) H' = -X F` (`derivative_subst`, `df`); `U = (1 - X^2/2) J` and
`V = -(X^2/2) J`, with `J` the series `(1-X)^(-1/2)` at `X^2`, satisfy the same system (`odeU`,
`odeV`); the system has one solution with given constant terms (`uniq`), so `egf = U`, whose
even coefficients are those of the former edition's series (`coeff_U_even`) and whose odd
coefficients vanish. Part (ii) follows from (i) and (iii).
-/

namespace OMA.S_oeis_a013302_c2
open PowerSeries

private def oddProduct (n : ℕ) : ℚ := Nat.doubleFactorial (2*n-1)

private lemma odd_succ (n : ℕ) : oddProduct (n+1) = (2*n+1) * oddProduct n := by
  rw [oddProduct, show 2*(n+1)-1 = 2*n+1 by omega, Nat.doubleFactorial_add_one]
  simp [oddProduct]

private lemma coeff_step (n : ℕ) :
    2 * ((n : ℚ)+1) * coeff (n+1) invSqrt = (2*n+1) * coeff n invSqrt := by
  have h := Ring.choose_smul_choose (-1/2 : ℚ) (Nat.le_succ n)
  simp [Nat.choose_succ_self_right, nsmul_eq_mul] at h
  simp only [invSqrt, coeff_rescale, binomialSeries_coeff, smul_eq_mul, mul_one, pow_succ]
  linear_combination -2 * (-1 : ℚ)^n * h

private lemma factorial_step (n : ℕ) : ((2*(n+1)).factorial : ℚ) =
    (2*n+2) * (2*n+1) * ((2*n).factorial : ℚ) := by
  rw [show 2*(n+1) = (2*n+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

private lemma weighted (n : ℕ) : ((2*n).factorial : ℚ) * coeff n invSqrt = oddProduct n ^ 2 := by
  induction n with
  | zero => simp [oddProduct, invSqrt]
  | succ n ih =>
    rw [factorial_step, odd_succ, mul_pow, ← ih]
    linear_combination ((2*(n : ℚ)+1) * ((2*n).factorial : ℚ)) * coeff_step n

private lemma a_zero : a 0 = 1 := by
  simp [a, invSqrt]
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp

private lemma a_succ (n : ℕ) : a (n+1) = n*(2*n+1) * oddProduct n ^ 2 := by
  have hX : coeff (n+1) (X * invSqrt) = coeff n invSqrt := by
    simp
  have h : coeff (n+1) ((1 - C (1/2 : ℚ) * X) * invSqrt) =
      coeff (n+1) invSqrt - 1/2 * coeff n invSqrt := by
    rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, hX]
  calc
    a (n+1) = ((2*(n+1)).factorial : ℚ) * coeff (n+1) invSqrt
        - ((n : ℚ)+1)*(2*n+1)*(((2*n).factorial : ℚ) * coeff n invSqrt) := by
      rw [a, h, factorial_step]
      ring
    _ = _ := by rw [weighted, weighted, odd_succ]; ring

open PowerSeries

/-- The series of `sinh`: coefficient `1/k!` at odd `k`. -/
private noncomputable def sinhSeries : PowerSeries ℚ :=
  mk fun k => if Odd k then 1 / (k.factorial : ℚ) else 0

private noncomputable abbrev f : PowerSeries ℚ := log ℚ - arctanh

private lemma cc_f : constantCoeff f = 0 := by
  rw [f, map_sub, constantCoeff_log, ← coeff_zero_eq_constantCoeff_apply]; simp [arctanh]

private lemma hf : HasSubst f := HasSubst.of_constantCoeff_zero' cc_f

private lemma d_cosh : d⁄dX ℚ coshSeries = sinhSeries := by
  ext n
  simp only [coeff_derivative, coshSeries, sinhSeries, coeff_mk]
  by_cases h : Odd n
  · have : Even (n+1) := h.add_one
    simp only [this, h, if_true, Nat.factorial_succ]
    push_cast
    field_simp
  · have : ¬ Even (n+1) := by
      rw [Nat.even_add_one]; simpa using h
    simp [this, h]

private lemma d_sinh : d⁄dX ℚ sinhSeries = coshSeries := by
  ext n
  simp only [coeff_derivative, coshSeries, sinhSeries, coeff_mk]
  by_cases h : Even n
  · have : Odd (n+1) := h.add_one
    simp only [this, h, if_true, Nat.factorial_succ]
    push_cast
    field_simp
  · have : ¬ Odd (n+1) := by
      rw [Nat.odd_add_one]; simpa using h
    simp [this, h]

private lemma one_add_X_mul_dlog : (1 + X : ℚ⟦X⟧) * d⁄dX ℚ (log ℚ) = 1 := by
  rw [deriv_log]
  ext n
  rw [add_mul, one_mul, map_add]
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul]
    simp [coeff_one, pow_succ]

private lemma coeff_one_sub_X2_mul (P : ℚ⟦X⟧) (n : ℕ) :
    coeff (n+1) ((1 - X^2) * P) = coeff (n+1) P - coeff (n-1) P * (if n = 0 then 0 else 1) := by
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  rcases n with _ | n
  · simp
  · simp [show 2 ≤ n + 1 + 1 by omega, show n + 1 + 1 - 2 = n by omega]

private lemma coeff_d_atanh (n : ℕ) : coeff n (d⁄dX ℚ arctanh) = if Even n then 1 else 0 := by
  rw [coeff_derivative]
  simp only [arctanh, coeff_mk, Nat.odd_add_one, Nat.not_odd_iff_even]
  split_ifs
  · push_cast; field_simp
  · simp

private lemma datanh : (1 - X^2 : ℚ⟦X⟧) * d⁄dX ℚ arctanh = 1 := by
  ext n
  rcases n with _ | n
  · simp only [sub_mul, one_mul, map_sub, coeff_zero_eq_constantCoeff_apply]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_d_atanh]; simp
  · rw [coeff_one_sub_X2_mul, coeff_d_atanh, coeff_d_atanh, coeff_one]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, show n + 1 + 1 ≠ 0 by omega, if_false,
        Nat.even_add_one, not_not]
      split_ifs <;> simp_all

private lemma df : (1 - X^2 : ℚ⟦X⟧) * d⁄dX ℚ f = -X := by
  have h1 := one_add_X_mul_dlog
  have h2 := datanh
  rw [f, map_sub]
  linear_combination (1 - X) * h1 - h2

private lemma cc_subst_zero (g : ℚ⟦X⟧) (hg : constantCoeff g = 0) : constantCoeff (g.subst f) = 0 := by
  have := constantCoeff_subst_eq_zero cc_f g hg
  exact this

private noncomputable abbrev F : ℚ⟦X⟧ := coshSeries.subst f
private noncomputable abbrev H : ℚ⟦X⟧ := sinhSeries.subst f

private lemma dF : d⁄dX ℚ F = H * d⁄dX ℚ f := by
  rw [F, derivative_subst hf, d_cosh]

private lemma dH : d⁄dX ℚ H = F * d⁄dX ℚ f := by
  rw [H, derivative_subst hf, d_sinh]

private lemma cH : constantCoeff H = 0 :=
  cc_subst_zero _ (by simp [sinhSeries, ← coeff_zero_eq_constantCoeff_apply])

private lemma cF : constantCoeff F = 1 := by
  have h1 : coshSeries = (coshSeries - 1) + 1 := by ring
  have h2 : F = (coshSeries - 1).subst f + 1 := by
    rw [F, subst_sub hf, ← coe_substAlgHom hf, map_one]; ring
  rw [h2, map_add, cc_subst_zero _ (by
    rw [map_sub, ← coeff_zero_eq_constantCoeff_apply]; simp [coshSeries])]
  simp

private noncomputable def J : ℚ⟦X⟧ := mk fun m => if Even m then coeff (m/2) invSqrt else 0

private lemma coeff_dJ (n : ℕ) : coeff n (d⁄dX ℚ J) = (if Even (n+1) then coeff ((n+1)/2) invSqrt else 0) * (n+1) := by
  rw [coeff_derivative]; simp [J]

private lemma hJ : (1 - X^2 : ℚ⟦X⟧) * d⁄dX ℚ J = X * J := by
  ext n
  rcases n with _ | n
  · simp only [sub_mul, one_mul, map_sub]
    rw [coeff_X_pow_mul', coeff_zero_X_mul, coeff_dJ]; simp
  · rw [coeff_one_sub_X2_mul, coeff_succ_X_mul, coeff_dJ]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have e1 : Even (k + k + 1 + 1) := ⟨k+1, by omega⟩
      have e2 : (k + k + 1 + 1) / 2 = k + 1 := by omega
      have e3 : (k + k) / 2 = k := by omega
      have hs := coeff_step k
      rcases k with _ | k
      · simp [J]
        rw [← coeff_zero_eq_constantCoeff_apply]
        linear_combination hs
      · rw [coeff_dJ, show k + 1 + (k + 1) - 1 = 2 * k + 1 by omega]
        have e4 : Even (2 * k + 1 + 1) := ⟨k+1, by omega⟩
        have e6 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        have e7 : Even (k + 1 + (k + 1)) := ⟨k+1, rfl⟩
        simp only [e1, e2, if_true, J, coeff_mk, e4, e3, e6, show k + 1 + (k + 1) ≠ 0 by omega,
          if_false]
        push_cast at hs ⊢
        rw [if_pos e7]
        linear_combination hs
    · have e1 : ¬ Even (2 * k + 1 + 1 + 1) := by
        rw [Nat.not_even_iff_odd]; exact ⟨k+1, by omega⟩
      have e4 : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
      rw [coeff_dJ, show 2 * k + 1 - 1 + 1 = 2 * k + 1 by omega]
      simp [e1, e4, J]

private noncomputable def U : ℚ⟦X⟧ := (1 - C (1/2 : ℚ) * X^2) * J
private noncomputable def V : ℚ⟦X⟧ := -(C (1/2 : ℚ) * X^2 * J)

private lemma dX2 : d⁄dX ℚ (X^2 : ℚ⟦X⟧) = 2 * X := by
  rw [Derivation.leibniz_pow, derivative_X]; simp

private lemma c2 : (C (1/2 : ℚ)) * 2 = 1 := by rw [show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm, ← map_mul]; norm_num

private lemma dU : d⁄dX ℚ U = -(X * J) + (1 - C (1/2 : ℚ) * X^2) * d⁄dX ℚ J := by
  rw [U, Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, dX2,
    derivative_C]
  linear_combination (-(X * J)) * c2

private lemma dV : d⁄dX ℚ V = -(X * J) - C (1/2 : ℚ) * X^2 * d⁄dX ℚ J := by
  rw [V, map_neg, Derivation.leibniz, Derivation.leibniz, dX2, derivative_C]
  simp only [smul_eq_mul]
  linear_combination (-(X * J)) * c2

private lemma odeU : (1 - X^2 : ℚ⟦X⟧) * d⁄dX ℚ U = -X * V := by
  rw [dU, V]
  linear_combination (1 - C (1/2 : ℚ) * X^2) * hJ + (-(X^3*J)) * c2

private lemma odeV : (1 - X^2 : ℚ⟦X⟧) * d⁄dX ℚ V = -X * U := by
  rw [dV, U]
  linear_combination (- C (1/2 : ℚ) * X^2) * hJ + (-(X^3*J)) * c2

private lemma uniq (P Q : ℚ⟦X⟧) (hP : (1 - X^2) * d⁄dX ℚ P = -X * Q) (hQ : (1 - X^2) * d⁄dX ℚ Q = -X * P)
    (p0 : coeff 0 P = 0) (q0 : coeff 0 Q = 0) : P = 0 ∧ Q = 0 := by
  have hrec (P Q : ℚ⟦X⟧) (hP : (1 - X^2) * d⁄dX ℚ P = -X * Q) (n : ℕ) :
      coeff (n+2) P * (n+2) = coeff n P * n - coeff n Q := by
    have := congrArg (coeff (n+1)) hP
    rw [coeff_one_sub_X2_mul, coeff_derivative, coeff_derivative, neg_mul, map_neg,
      coeff_succ_X_mul] at this
    rcases n with _ | n
    · simp at this ⊢; linarith
    · simp only [show n + 1 ≠ 0 by omega, if_false, mul_one, Nat.add_sub_cancel] at this
      push_cast at this ⊢; linarith
  have one (P Q : ℚ⟦X⟧) (hP : (1 - X^2) * d⁄dX ℚ P = -X * Q) : coeff 1 P = 0 := by
    have := congrArg (coeff 0) hP
    simp only [sub_mul, one_mul, map_sub, coeff_X_pow_mul', neg_mul, map_neg, coeff_zero_X_mul,
      coeff_derivative] at this
    simpa using this
  have key : ∀ n, coeff n P = 0 ∧ coeff (n+1) P = 0 ∧ coeff n Q = 0 ∧ coeff (n+1) Q = 0 := by
    intro n
    induction n with
    | zero => exact ⟨p0, one P Q hP, q0, one Q P hQ⟩
    | succ n ih =>
      obtain ⟨a1, a2, a3, a4⟩ := ih
      have r1 := hrec P Q hP n
      have r2 := hrec Q P hQ n
      rw [a1, a3] at r1 r2
      have hn : ((n : ℚ) + 2) ≠ 0 := by positivity
      refine ⟨a2, ?_, a4, ?_⟩
      · have : coeff (n+2) P * (n+2) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hn
      · have : coeff (n+2) Q * (n+2) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hn
  exact ⟨by ext n; simpa using (key n).1, by ext n; simpa using (key n).2.2.1⟩

private lemma cInv : constantCoeff invSqrt = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [invSqrt]

private lemma F_eq : F = U := by
  have h := uniq (F - U) (H - V)
    (by rw [map_sub, mul_sub, dF, odeU]; linear_combination H * df)
    (by rw [map_sub, mul_sub, dH, odeV]; linear_combination F * df)
    (by rw [map_sub, coeff_zero_eq_constantCoeff_apply, cF, U]; simp [J, cInv])
    (by rw [map_sub, coeff_zero_eq_constantCoeff_apply, cH, V]; simp)
  exact sub_eq_zero.mp h.1

private lemma egf_eq : egf = U := F_eq

private lemma coeff_U_even (n : ℕ) : coeff (2*n) U = coeff n ((1 - C (1/2 : ℚ) * X) * invSqrt) := by
  rw [U, sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_X_pow_mul', sub_mul, one_mul,
    mul_assoc, map_sub, coeff_C_mul]
  rcases n with _ | m
  · simp [J, coeff_zero_X_mul]
  · rw [coeff_succ_X_mul]
    simp only [J, coeff_mk, show 2 ≤ 2 * (m+1) by omega, if_true,
      show 2 * (m+1) - 2 = 2 * m by omega, even_two_mul,
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

private lemma coeff_U_odd (n : ℕ) : coeff (2*n+1) U = 0 := by
  rw [U, sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_X_pow_mul']
  have h1 : ¬ Even (2*n+1) := by rw [Nat.not_even_iff_odd]; exact ⟨n, rfl⟩
  rcases n with _ | m
  · simp [J]
  · have h2 : ¬ Even (2*(m+1)-1) := by rw [Nat.not_even_iff_odd]; exact ⟨m, by omega⟩
    simp [J, h1, h2]

private theorem part2 : (∀ n, b n = a n) ∧ ∀ n, coeff (2*n+1) egf = 0 := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · rw [b, a, egf_eq, coeff_U_even]
  · rw [egf_eq, coeff_U_odd]

theorem partI : ((∀ n : ℕ, 2 ≤ n → let x : ℚ := n
      a n + 2 * (-2*x^2 + 2*x - 3) * a (n-1)
        + 3 * (2*x - 3) * (2*x - 5) * a (n-2) = 0) ∧
    (∀ n : ℕ, 1 ≤ n → let x : ℚ := n
      a n = (4*x - 5) * (Nat.doubleFactorial (2*n-3) : ℚ)^2
        + (2*x - 3)^2 * a (n-1))) := by
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    cases k with
    | zero => norm_num [a_succ, a_zero, oddProduct]
    | succ k =>
      simp only [Nat.add_sub_cancel]
      rw [show k+1+2-1 = k+1+1 by omega]
      change a ((k+1+1)+1) + _ + _ = 0
      rw [a_succ, a_succ, a_succ, odd_succ (k+1), odd_succ k]
      push_cast
      ring
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    cases k with
    | zero => norm_num [a_succ, a_zero, oddProduct]
    | succ k =>
      simp only [Nat.add_sub_cancel]
      rw [a_succ, a_succ, show 2*(k+1+1)-3 = 2*k+1 by omega]
      have hd : (Nat.doubleFactorial (2*k+1) : ℚ) = oddProduct (k+1) := by
        unfold oddProduct
        rw [show 2*(k+1)-1 = 2*k+1 by omega]
      rw [hd, odd_succ]
      push_cast
      ring

end OMA.S_oeis_a013302_c2

open OMA.S_oeis_a013302_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a013302_c2.main := by
  obtain ⟨h1, h2⟩ := partI
  obtain ⟨hb, hodd⟩ := part2
  refine ⟨⟨h1, h2⟩, ⟨fun n hn => ?_, fun n hn => ?_⟩, hb, hodd⟩
  · simp only [hb]; exact h1 n hn
  · simp only [hb]; exact h2 n hn
