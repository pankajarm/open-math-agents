import OMAStatements.S_oeis_a100095_c2

/-!
# Proof of `oeis-a100095-c2`

- Part 1 (`parent_ode`, `kotesovec_a`, `parent_rec`): First-order ODE for the parent algebraic
  generating function `F = (X - 4*X^3 + X^2*S) * (1 - 9*X^2 + 20*X^4)⁻¹`, yielding Kotesovec's
  three-term recurrence and Mathar's six-term recurrence, adapted from the parent proofs of
  `oeis-a100095` by `@pattie7703` (PR 19493), `@PrimordialAA`, `@czm111111` (PR 374462), and
  `@Cameron-Lyons` (latest shortening on main).
- Part 2 (`invChebGF_eq_F`, `aInv_eq_a`, `invChebGF_eq_catalan`, `cheb_inversion`): Identifies
  the basis series `Q m = ∑_{k ≥ 0} C(m + 2k, k) X^(m + 2k)` as `S⁻¹ * t^m` where
  `t = X * catalanGF.subst (X^2)` satisfies `2*X*t = 1 - S` and `t = X*(1 + t^2)`. Truncating
  the Fibonacci expansion gives `S * (1 - t - t^2) * invChebGF = t`, which yields
  `invChebGF = S⁻¹ * fibGF.subst t`, the parent algebraic g.f. `(aInv n : ℚ) = a n`, and the
  inverse Chebyshev identity `(1 - X^2)/(1 + X^2) * invChebGF(X/(1 + X^2)) = fibGF`.
- Part 3 (`aInv_odd`): Shows `invChebGF - X * (1 - 5*X^2)⁻¹` has zero odd coefficients, proving
  `aInv (2*k + 1) = 5^k`.

Credit: `@pankajarm`; extending `oeis-a100095` by `@vivanpoddar` (statement PR 17383),
`@pattie7703` (first proof PR 19493), `@PrimordialAA`, `@czm111111` (PR 374462), and
`@Cameron-Lyons` (proof shortenings on main).
-/

namespace A100095C2

open PowerSeries OMA.S_oeis_a100095_c2

private noncomputable abbrev D := d⁄dX ℚ

private noncomputable def F : PowerSeries ℚ :=
  (X - 4 * X ^ 3 + (X ^ 2) * S) * (1 - 9 * X ^ 2 + 20 * X ^ 4 : PowerSeries ℚ)⁻¹

private lemma S_sq : S ^ 2 = 1 - 4 * X ^ 2 := by
  rw [sq S, S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_mul,
    ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat]
  simp [substAlgHom_X, R, sub_eq_add_neg]

private lemma S_const : constantCoeff S = 1 := by
  have hR : (R - 1).constantCoeff = 0 := by simp [R]
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' hR
  have hf : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).constantCoeff = 0 := by
    simp [PowerSeries.binomialSeries]
  have h0 := PowerSeries.constantCoeff_subst_eq_zero hR
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) hf
  rw [← coe_substAlgHom u, map_sub, map_one, coe_substAlgHom u, ← S] at h0
  simp only [map_sub, map_one] at h0
  change constantCoeff S - 1 = 0 at h0
  linarith

private lemma D_eq_zero_imp (P : PowerSeries ℚ) (hD : D P = 0) :
    P = C (constantCoeff P) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have hc := congrArg (coeff n) hD
    rw [coeff_derivative, map_zero] at hc
    have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hzero : coeff (n + 1) P = 0 := by
      rcases mul_eq_zero.mp hc with h | h
      · exact h
      · exact absurd h hne
    rw [hzero, coeff_C]
    simp

private lemma coeff_X_mul_eq (n : ℕ) (P : PowerSeries ℚ) :
    coeff n (X * P) = if 1 ≤ n then coeff (n - 1) P else 0 := by
  simpa only [pow_one] using coeff_X_pow_mul' P 1 n

private lemma X_mul_cancel {P Q : PowerSeries ℚ} (h : X * P = X * Q) : P = Q := by
  ext n
  have := congrArg (coeff (n + 1)) h
  simpa [coeff_X_mul_eq] using this

private lemma nz_of_const_ne_zero {P : PowerSeries ℚ} (hP : constantCoeff P ≠ 0) : P ≠ 0 := by
  intro hz
  exact hP (by rw [hz, map_zero])

private lemma parent_ode :
    (-2 + 18 * X ^ 2 - 40 * X ^ 4) * (X * D F) +
      (4 - 8 * X ^ 2 - 40 * X ^ 4) * F = 2 * X := by
  have hS : S ^ 2 = 1 - 4 * X ^ 2 := S_sq
  have e : F * (1 - 9 * X ^ 2 + 20 * X ^ 4) = X - 4 * X ^ 3 + X ^ 2 * S :=
    (eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 rfl
  have ds := congrArg D hS
  have df := congrArg D e
  simp [D, ← map_ofNat C, Derivation.leibniz] at ds df
  simp only [map_ofNat] at ds df
  apply mul_left_cancel₀ (a := (1 - 4 * X ^ 2 : PowerSeries ℚ))
  · exact nz_of_const_ne_zero (by simp)
  · linear_combination (-2 * X * (1 - 4 * X ^ 2)) * df + (4 - 24 * X ^ 2) * e -
      X ^ 3 * S * ds + 2 * X ^ 3 * D S * hS

private lemma coeff_X_mul_D (P : PowerSeries ℚ) (i : ℕ) :
    coeff i (X * D P) = i * coeff i P := by
  cases i <;> simp [D, coeff_derivative, mul_comm]

private lemma kotesovec_a : ∀ n : ℕ, 4 ≤ n →
    ((n : ℚ) - 2) * a n = (9 * (n : ℚ) - 22) * a (n - 2) - 20 * ((n : ℚ) - 3) * a (n - 4) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hc := congrArg (coeff (m + 4)) parent_ode
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, coeff_X_mul_D,
    coeff_X_pow_mul', D, coeff_derivative] at hc
  change (((m + 4 : ℕ) : ℚ) - 2) * coeff (m + 4) F =
    (9 * ((m + 4 : ℕ) : ℚ) - 22) * coeff (m + 4 - 2) F -
      20 * (((m + 4 : ℕ) : ℚ) - 3) * coeff (m + 4 - 4) F
  simp only [show m + 4 - 2 = m + 2 by omega, show m + 4 - 4 = m by omega]
  push_cast at hc ⊢
  linarith

private lemma parent_rec : ∀ n : ℕ, 5 ≤ n →
    (-(n : ℚ) + 2) * a n + (-(n : ℚ) + 3) * a (n - 1) + (9 * (n : ℚ) - 22) * a (n - 2)
      + (9 * (n : ℚ) - 31) * a (n - 3) + (-20 * (n : ℚ) + 60) * a (n - 4)
      + (-20 * (n : ℚ) + 80) * a (n - 5) = 0 := by
  intro n hn
  have h1 := kotesovec_a n (by omega)
  have h2 := kotesovec_a (n - 1) (by omega)
  have hs1 : n - 1 - 2 = n - 3 := by omega
  have hs2 : n - 1 - 4 = n - 5 := by omega
  rw [hs1, hs2, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h2
  linarith

private lemma central_binom_step (k : ℕ) :
    (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega] at h1
  rw [show 2 * k - k = k by omega] at h2
  have h3 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have h4 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  rw [h3, h4] at h1
  have hpos : 0 < (k + 1) * (k.factorial * k.factorial) :=
    Nat.mul_pos (Nat.succ_pos k) (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos k))
  have heq :
      ((k + 1) * (2 * (k + 1)).choose (k + 1)) * ((k + 1) * (k.factorial * k.factorial)) =
        (2 * (2 * k + 1) * (2 * k).choose k) * ((k + 1) * (k.factorial * k.factorial)) := by
    calc
      ((k + 1) * (2 * (k + 1)).choose (k + 1)) * ((k + 1) * (k.factorial * k.factorial))
          = (2 * (k + 1)).choose (k + 1) * ((k + 1) * k.factorial) * ((k + 1) * k.factorial) := by
            ring
      _ = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := h1
      _ = (2 * k + 2) * (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) := by
            rw [← h2]
      _ = (2 * (2 * k + 1) * (2 * k).choose k) * ((k + 1) * (k.factorial * k.factorial)) := by
            ring
  exact Nat.eq_of_mul_eq_mul_right hpos heq

private lemma central_binom_half (k : ℕ) :
    (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1).choose k := by
  have h := Nat.add_one_mul_choose_eq (2 * k + 1) k
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) (by linarith)

/-- Basis power series `Q m = ∑_{k ≥ 0} C(m + 2k, k) X^(m + 2k)`. -/
private noncomputable def Q (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if m ≤ n ∧ (n - m) % 2 = 0 then (n.choose ((n - m) / 2) : ℚ) else 0

private lemma Q0_ode : (1 - 4 * X ^ 2) * D (Q 0) = 4 * X * Q 0 := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  simp only [← map_ofNat C, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul_eq]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · cases k with
    | zero => simp [D, Q, coeff_derivative]
    | succ k =>
      have hk2 : ¬ (2 * (k + 1) - 1) % 2 = 0 := by omega
      have hge1 : 1 ≤ 2 * (k + 1) := by omega
      have hge2 : 2 ≤ 2 * (k + 1) := by omega
      have hs : 2 * (k + 1) - 2 + 1 = 2 * (k + 1) - 1 := by omega
      simp [D, Q, coeff_derivative, hge1, hge2, hs, hk2]
  · cases k with
    | zero =>
      simp [D, Q, coeff_derivative]
      norm_num
    | succ k =>
      have hge1 : 1 ≤ 2 * (k + 1) + 1 := by omega
      have hge2 : 2 ≤ 2 * (k + 1) + 1 := by omega
      simp only [hge1, hge2, ↓reduceIte, coeff_derivative, D]
      have hs1 : 2 * (k + 1) + 1 + 1 = 2 * (k + 2) := by omega
      have hs3 : 2 * (k + 1) + 1 - 1 = 2 * (k + 1) := by omega
      have hs4 : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
      have hs5 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      have hev1 : (2 * (k + 2)) % 2 = 0 := by omega
      have hev2 : (2 * (k + 1)) % 2 = 0 := by omega
      simp only [hs1, hs3, hs4, hs5, Q, coeff_mk, Nat.zero_le, Nat.sub_zero, hev1, hev2, and_self,
        ↓reduceIte, show 2 * (k + 2) / 2 = k + 2 by omega, show 2 * (k + 1) / 2 = k + 1 by omega]
      have hstep : (((k + 2 : ℕ) : ℚ)) * ((2 * (k + 2)).choose (k + 2) : ℚ) =
          2 * (2 * ((k + 1 : ℕ) : ℚ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℚ) := by
        exact_mod_cast central_binom_step (k + 1)
      push_cast at hstep ⊢
      linarith

private lemma S_mul_Q0 : S * Q 0 = 1 := by
  have hS : S ^ 2 = 1 - 4 * X ^ 2 := S_sq
  have ds := congrArg D hS
  simp [D, ← map_ofNat C, Derivation.leibniz] at ds
  simp only [map_ofNat] at ds
  have hD0 : 2 * S * (1 - 4 * X ^ 2) * D (S * Q 0) = 0 := by
    have hleib : D (S * Q 0) = D S * Q 0 + S * D (Q 0) := by
      simp [D, Derivation.leibniz]
      ring
    rw [hleib]
    have hQ0 := Q0_ode
    linear_combination (1 - 4 * X ^ 2) * Q 0 * ds + 2 * S ^ 2 * hQ0 +
      8 * X * Q 0 * hS
  have hD : D (S * Q 0) = 0 := by
    apply mul_left_cancel₀ (a := 2 * S * (1 - 4 * X ^ 2))
    · exact nz_of_const_ne_zero (by simp [S_const, ← map_ofNat C])
    · simpa using hD0
  have hC := D_eq_zero_imp (S * Q 0) hD
  have hconst : constantCoeff (S * Q 0) = 1 := by
    simp [S_const, Q]
  rw [hconst, map_one] at hC
  exact hC

private noncomputable def tSeries : PowerSeries ℚ :=
  X * catalanGF.subst (X ^ 2)

private lemma coeff_catalan_subst (n : ℕ) :
    coeff n (catalanGF.subst (X ^ 2)) =
      if n % 2 = 0 then ((2 * (n / 2)).choose (n / 2) : ℚ) / (((n / 2 : ℕ) : ℚ) + 1) else 0 := by
  have hu : HasSubst (X ^ 2 : PowerSeries ℚ) := .of_constantCoeff_zero' (by simp)
  rw [PowerSeries.coeff_subst' hu]
  have hpow (k : ℕ) : coeff n ((X ^ 2 : PowerSeries ℚ) ^ k) = if n = 2 * k then 1 else 0 := by
    rw [← pow_mul, coeff_X_pow]
  simp only [smul_eq_mul, hpow, mul_ite, mul_one, mul_zero]
  split_ifs with hev
  · rw [finsum_eq_single _ (n / 2)]
    · have hEq : n = 2 * (n / 2) := by omega
      rw [if_pos hEq]
      simp [catalanGF]
    · intro k hk
      have hne : n ≠ 2 * k := by omega
      simp [hne]
  · refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    have hne : n ≠ 2 * k := by omega
    simp [hne]

private lemma S_eq_one_sub_two_X_t : S = 1 - 2 * X * tSeries := by
  set T : PowerSeries ℚ := 1 - 2 * X * tSeries
  have hT_coeff (n : ℕ) :
      coeff n T =
        if n = 0 then 1
        else if n % 2 = 0 then
          -2 * (((2 * (n / 2 - 1)).choose (n / 2 - 1) : ℚ) / (((n / 2 - 1 : ℕ) : ℚ) + 1))
        else 0 := by
    have hT : T = 1 - C 2 * (X ^ 2 * catalanGF.subst (X ^ 2)) := by
      simp only [T, tSeries, map_ofNat]; ring
    rw [hT, map_sub, coeff_C_mul, coeff_X_pow_mul']
    rcases n with _ | _ | n
    · simp
    · simp
    · have hge : 2 ≤ n + 2 := by omega
      have hne : n + 2 ≠ 0 := by omega
      have hsub : n + 2 - 2 = n := by omega
      have hmod : (n + 2) % 2 = 0 ↔ n % 2 = 0 := by omega
      have hdiv : (n + 2) / 2 - 1 = n / 2 := by omega
      change coeff (n + 2) 1 - 2 * (if 2 ≤ n + 2 then coeff (n + 2 - 2) (catalanGF.subst (X ^ 2)) else 0) =
        if n + 2 = 0 then 1
        else if (n + 2) % 2 = 0 then
          -2 * (((2 * ((n + 2) / 2 - 1)).choose ((n + 2) / 2 - 1) : ℚ) / ((((n + 2) / 2 - 1 : ℕ) : ℚ) + 1))
        else 0
      simp only [hge, hne, hsub, hmod, hdiv, ↓reduceIte, coeff_one, zero_sub, coeff_catalan_subst]
      split_ifs <;> ring
  have hT_ode : (1 - 4 * X ^ 2) * D T = -4 * X * T := by
    ext n
    rw [sub_mul, one_mul, map_sub]
    simp only [← map_ofNat C, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul_eq,
      neg_mul, map_neg]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · cases k with
      | zero =>
        simp [D, coeff_derivative, hT_coeff]
      | succ k =>
        have hge1 : 1 ≤ 2 * (k + 1) := by omega
        have hge2 : 2 ≤ 2 * (k + 1) := by omega
        have hs : 2 * (k + 1) - 2 + 1 = 2 * (k + 1) - 1 := by omega
        have hne0 : 2 * (k + 1) - 1 ≠ 0 := by omega
        have hk2 : ¬ (2 * (k + 1) - 1) % 2 = 0 := by omega
        simp [D, coeff_derivative, hT_coeff, hge1, hge2, hs, hne0, hk2]
    · cases k with
      | zero =>
        simp [D, coeff_derivative, hT_coeff]
        norm_num
      | succ k =>
        have hge1 : 1 ≤ 2 * (k + 1) + 1 := by omega
        have hge2 : 2 ≤ 2 * (k + 1) + 1 := by omega
        simp only [hge1, hge2, ↓reduceIte, D, coeff_derivative, hT_coeff]
        have hs1 : 2 * (k + 1) + 1 + 1 = 2 * (k + 2) := by omega
        have hs3 : 2 * (k + 1) + 1 - 1 = 2 * (k + 1) := by omega
        have hs4 : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
        have hs5 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        have hne1 : 2 * (k + 2) ≠ 0 := by omega
        have hne2 : 2 * (k + 1) ≠ 0 := by omega
        have hev1 : (2 * (k + 2)) % 2 = 0 := by omega
        have hev2 : (2 * (k + 1)) % 2 = 0 := by omega
        simp only [hs1, hs3, hs4, hs5, hne1, hne2, hev1, hev2, ↓reduceIte,
          show 2 * (k + 2) / 2 - 1 = k + 1 by omega, show 2 * (k + 1) / 2 - 1 = k by omega]
        have hstep : (((k + 1 : ℕ) : ℚ)) * ((2 * (k + 1)).choose (k + 1) : ℚ) =
            2 * (2 * (k : ℚ) + 1) * ((2 * k).choose k : ℚ) := by
          exact_mod_cast central_binom_step k
        have hneA : ((k : ℚ) + 1) ≠ 0 := by positivity
        have hneB : ((k : ℚ) + 1 + 1) ≠ 0 := by positivity
        push_cast at hstep ⊢
        field_simp
        nlinarith [hstep]
  have hD0 : (1 - 4 * X ^ 2) * D (T * Q 0) = 0 := by
    have hleib : D (T * Q 0) = D T * Q 0 + T * D (Q 0) := by
      simp [D, Derivation.leibniz]
      ring
    rw [hleib]
    linear_combination Q 0 * hT_ode + T * Q0_ode
  have hD : D (T * Q 0) = 0 := by
    apply mul_left_cancel₀ (a := (1 - 4 * X ^ 2 : PowerSeries ℚ))
    · exact nz_of_const_ne_zero (by simp)
    · simpa using hD0
  have hTQ : T * Q 0 = 1 := by
    have hC := D_eq_zero_imp (T * Q 0) hD
    have hconst : constantCoeff (T * Q 0) = 1 := by
      simp [map_mul, ← coeff_zero_eq_constantCoeff, hT_coeff, Q]
    rw [hconst, map_one] at hC
    exact hC
  calc
    S = S * 1 := (mul_one S).symm
    _ = S * (T * Q 0) := by rw [hTQ]
    _ = T * (S * Q 0) := by ring
    _ = T * 1 := by rw [S_mul_Q0]
    _ = T := mul_one T

private lemma tSeries_quad : tSeries = X * (1 + tSeries ^ 2) := by
  have h1 : 2 * X * tSeries = 1 - S := by
    linear_combination S_eq_one_sub_two_X_t
  have h2 : 4 * X ^ 2 * tSeries ^ 2 = (1 - S) ^ 2 := by
    linear_combination (2 * X * tSeries + (1 - S)) * h1
  have h3 : 4 * X ^ 2 * (1 + tSeries ^ 2) = 4 * X * tSeries := by
    linear_combination h2 - 2 * h1 + S_sq
  have h4 : X * (X * (1 + tSeries ^ 2)) = X * tSeries := by
    have h4' : (C 4 : PowerSeries ℚ) * (X * (X * (1 + tSeries ^ 2))) =
        (C 4 : PowerSeries ℚ) * (X * tSeries) := by
      simp only [map_ofNat]
      linear_combination h3
    exact mul_left_cancel₀ (nz_of_const_ne_zero (by simp)) h4'
  exact (X_mul_cancel h4).symm

private lemma Q0_eq_one_add_two_X_Q1 : Q 0 = 1 + 2 * X * Q 1 := by
  ext n
  rw [map_add, show (2 : PowerSeries ℚ) * X * Q 1 = C 2 * (X * Q 1) by
    simp only [map_ofNat]; ring, coeff_C_mul, coeff_X_mul_eq]
  cases n with
  | zero => simp [Q]
  | succ n =>
    simp only [show 1 ≤ n + 1 by omega, ↓reduceIte, show n + 1 - 1 = n by omega]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · cases k with
      | zero => simp [Q]
      | succ k =>
        have hk2 : ¬ (2 * (k + 1) - 1) % 2 = 0 := by omega
        simp [Q, hk2]
    · have h2 : 1 ≤ 2 * k + 1 ∧ (2 * k + 1 - 1) % 2 = 0 := ⟨by omega, by omega⟩
      simp only [Q, coeff_mk, Nat.zero_le, Nat.sub_zero, h2, and_self, ↓reduceIte,
        coeff_one, show (2 * k + 1 - 1) / 2 = k by omega,
        show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
      have hne : 2 * (k + 1) ≠ 0 := by omega
      have hev : (2 * (k + 1)) % 2 = 0 := by omega
      have hdiv : 2 * (k + 1) / 2 = k + 1 := by omega
      simp only [hne, hev, hdiv, ↓reduceIte, zero_add]
      exact_mod_cast central_binom_half k

private lemma Q_rec (m : ℕ) : X * Q (m + 2) + X * Q m = Q (m + 1) := by
  ext n
  rw [map_add, coeff_X_mul_eq, coeff_X_mul_eq]
  cases n with
  | zero => simp [Q]
  | succ n =>
    simp only [show 1 ≤ n + 1 by omega, ↓reduceIte, show n + 1 - 1 = n by omega, Q, coeff_mk]
    by_cases hm : m + 1 ≤ n + 1 ∧ (n + 1 - (m + 1)) % 2 = 0
    · have hm0 : m ≤ n ∧ (n - m) % 2 = 0 := ⟨by omega, by omega⟩
      have hd0 : (n + 1 - (m + 1)) / 2 = (n - m) / 2 := by omega
      by_cases hm2 : m + 2 ≤ n
      · have hm2' : m + 2 ≤ n ∧ (n - (m + 2)) % 2 = 0 := ⟨hm2, by omega⟩
        simp only [hm, hm0, hm2', hd0]
        set k := (n - m) / 2
        have hk : 1 ≤ k := by omega
        have hd2 : (n - (m + 2)) / 2 = k - 1 := by omega
        rw [hd2]
        have hch : n.choose (k - 1) + n.choose k = (n + 1).choose k := by
          obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hk
          rw [hj, show j + 1 - 1 = j by omega, Nat.choose_succ_succ]
        exact_mod_cast hch
      · have hnm : n = m := by omega
        rw [hnm]
        simp
    · have hnot1 : ¬ (m + 2 ≤ n ∧ (n - (m + 2)) % 2 = 0) := by omega
      have hnot2 : ¬ (m ≤ n ∧ (n - m) % 2 = 0) := by omega
      simp [hnot1, hnot2]

private lemma S_mul_Q (m : ℕ) : S * Q m = tSeries ^ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simpa using S_mul_Q0
    | 1 =>
      have h1 : 2 * X * (S * Q 1) = 2 * X * tSeries := by
        have hS := S_eq_one_sub_two_X_t
        have hQ := Q0_eq_one_add_two_X_Q1
        have hSQ := S_mul_Q0
        linear_combination hSQ - S * hQ - hS
      have h2 : (C 2 : PowerSeries ℚ) * (X * (S * Q 1)) = (C 2 : PowerSeries ℚ) * (X * tSeries) := by
        simp only [map_ofNat]
        linear_combination h1
      have h3 := X_mul_cancel (mul_left_cancel₀ (nz_of_const_ne_zero (by simp)) h2)
      simpa using h3
    | m + 2 =>
      have ih0 := ih m (by omega)
      have ih1 := ih (m + 1) (by omega)
      have hrec := Q_rec m
      have hq := tSeries_quad
      have hmul : X * (S * Q (m + 2)) = X * tSeries ^ (m + 2) := by
        calc
          X * (S * Q (m + 2)) = S * (X * Q (m + 2)) := by ring
          _ = S * (Q (m + 1) - X * Q m) := by linear_combination S * hrec
          _ = S * Q (m + 1) - X * (S * Q m) := by ring
          _ = tSeries ^ (m + 1) - X * tSeries ^ m := by rw [ih1, ih0]
          _ = tSeries ^ m * (tSeries - X) := by rw [pow_succ]; ring
          _ = tSeries ^ m * (X * tSeries ^ 2) := by linear_combination tSeries ^ m * hq
          _ = X * tSeries ^ (m + 2) := by rw [pow_add]; ring
      exact X_mul_cancel hmul

private lemma coeff_invChebGF_eq_sum (n N : ℕ) (hnN : n ≤ N) :
    coeff n invChebGF = coeff n (∑ m ∈ Finset.range (N + 1), C (Nat.fib m : ℚ) * Q m) := by
  rw [map_sum]
  simp only [coeff_C_mul, Q, coeff_mk, invChebGF, aInv, Nat.cast_sum, Nat.cast_mul]
  symm
  have hfilter :
      ∑ m ∈ Finset.range (N + 1),
          (Nat.fib m : ℚ) * (if m ≤ n ∧ (n - m) % 2 = 0 then (n.choose ((n - m) / 2) : ℚ) else 0) =
        ∑ m ∈ (Finset.range (N + 1)).filter (fun m => m ≤ n ∧ (n - m) % 2 = 0),
          (Nat.fib m : ℚ) * (n.choose ((n - m) / 2) : ℚ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  rw [hfilter]
  refine Finset.sum_nbij (fun m => (n - m) / 2) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
    omega
  · intro m₁ hm₁ m₂ hm₂ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
    dsimp only at h
    omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_range] at hk
    refine ⟨n - 2 * k, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      omega
    · dsimp only
      omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    have hsub : n - 2 * ((n - m) / 2) = m := by omega
    rw [hsub, mul_comm]

private lemma coeff_tSeries_pow_zero (k n : ℕ) (h : n < k) :
    coeff n (tSeries ^ k) = 0 := by
  have hdiv : tSeries ^ k = X ^ k * (catalanGF.subst (X ^ 2)) ^ k := by
    rw [tSeries, mul_pow]
  rw [hdiv, coeff_X_pow_mul']
  simp [show ¬ k ≤ n by omega]

private lemma fib_telescoping (N : ℕ) :
    (1 - tSeries - tSeries ^ 2) *
        (∑ m ∈ Finset.range (N + 1), C (Nat.fib m : ℚ) * tSeries ^ m) =
      tSeries - C (Nat.fib (N + 1) : ℚ) * tSeries ^ (N + 1) -
        C (Nat.fib N : ℚ) * tSeries ^ (N + 2) := by
  induction N with
  | zero =>
    simp [Nat.fib_zero, Nat.fib_one]
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.fib_add_two]
    simp only [Nat.cast_add, map_add]
    ring

private lemma S_fib_invChebGF : S * (1 - tSeries - tSeries ^ 2) * invChebGF = tSeries := by
  ext N
  set B : PowerSeries ℚ := ∑ m ∈ Finset.range (N + 1), C (Nat.fib m : ℚ) * Q m
  have hagree : ∀ j ≤ N, coeff j invChebGF = coeff j B := fun j hj =>
    coeff_invChebGF_eq_sum j N hj
  have hmul_eq :
      coeff N ((S * (1 - tSeries - tSeries ^ 2)) * invChebGF) =
        coeff N ((S * (1 - tSeries - tSeries ^ 2)) * B) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (S * (1 - tSeries - tSeries ^ 2)) * coeff j invChebGF),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (S * (1 - tSeries - tSeries ^ 2)) * coeff j B)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hagree (N - j) (Nat.sub_le N j)]
  rw [hmul_eq]
  have hSB : S * B = ∑ m ∈ Finset.range (N + 1), C (Nat.fib m : ℚ) * tSeries ^ m := by
    dsimp only [B]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, mul_comm S (C (Nat.fib m : ℚ)), mul_assoc, S_mul_Q m]
  have hprod :
      S * (1 - tSeries - tSeries ^ 2) * B =
        tSeries - C (Nat.fib (N + 1) : ℚ) * tSeries ^ (N + 1) -
          C (Nat.fib N : ℚ) * tSeries ^ (N + 2) := by
    calc
      S * (1 - tSeries - tSeries ^ 2) * B = (1 - tSeries - tSeries ^ 2) * (S * B) := by ring
      _ = (1 - tSeries - tSeries ^ 2) *
            (∑ m ∈ Finset.range (N + 1), C (Nat.fib m : ℚ) * tSeries ^ m) := by rw [hSB]
      _ = _ := fib_telescoping N
  rw [hprod, map_sub, map_sub, coeff_C_mul, coeff_C_mul,
    coeff_tSeries_pow_zero (N + 1) N (by omega),
    coeff_tSeries_pow_zero (N + 2) N (by omega)]
  ring

private lemma invChebGF_eq_F : invChebGF = F := by
  have hmain := S_fib_invChebGF
  have h2Xt : 2 * X * tSeries = 1 - S := by
    linear_combination S_eq_one_sub_two_X_t
  have hquad := tSeries_quad
  have hS2 := S_sq
  have hscaled :
      4 * X ^ 2 * ((1 - 9 * X ^ 2 + 20 * X ^ 4) * invChebGF) =
        4 * X ^ 2 * (X - 4 * X ^ 3 + X ^ 2 * S) := by
    have hlin :
        2 * X ^ 2 * (1 - tSeries - tSeries ^ 2) =
          (4 * X ^ 2 - 1 - X) + (1 + X) * S := by
      linear_combination 2 * X * hquad - (1 + X) * h2Xt
    have hstep :
        S * ((4 * X ^ 2 - 1 - X) + (1 + X) * S) * invChebGF = X * (1 - S) := by
      linear_combination 2 * X ^ 2 * hmain - S * invChebGF * hlin + X * h2Xt
    set u : PowerSeries ℚ := 1 - 4 * X ^ 2
    set U : PowerSeries ℚ := (1 + X) * u + (u + X) * S
    have hfactor : S * ((4 * X ^ 2 - 1 - X) + (1 + X) * S) = (1 + X) * u - (u + X) * S := by
      dsimp only [u]
      linear_combination (1 + X) * hS2
    have hLHS :
        U * (S * ((4 * X ^ 2 - 1 - X) + (1 + X) * S)) =
          4 * X ^ 2 * (1 - 9 * X ^ 2 + 20 * X ^ 4) := by
      rw [hfactor]
      have hdiff : U * ((1 + X) * u - (u + X) * S) = (1 + X) ^ 2 * u ^ 2 - (u + X) ^ 2 * S ^ 2 := by
        dsimp only [U]
        ring
      rw [hdiff, hS2]
      dsimp only [u]
      ring
    have hRHS :
        U * (X * (1 - S)) = 4 * X ^ 2 * (X - 4 * X ^ 3 + X ^ 2 * S) := by
      have hexp :
          U * (X * (1 - S)) =
            X * ((1 + X) * u - (u + X) * S ^ 2 + (u + X - (1 + X) * u) * S) := by
        dsimp only [U]
        ring
      rw [hexp, hS2]
      dsimp only [u]
      ring
    linear_combination U * hstep - invChebGF * hLHS + hRHS
  have h4 : (C 4 : PowerSeries ℚ) * (X * (X * ((1 - 9 * X ^ 2 + 20 * X ^ 4) * invChebGF))) =
      (C 4 : PowerSeries ℚ) * (X * (X * (X - 4 * X ^ 3 + X ^ 2 * S))) := by
    simp only [map_ofNat]
    linear_combination hscaled
  have hrel : (1 - 9 * X ^ 2 + 20 * X ^ 4) * invChebGF = X - 4 * X ^ 3 + X ^ 2 * S :=
    X_mul_cancel (X_mul_cancel (mul_left_cancel₀ (nz_of_const_ne_zero (by simp)) h4))
  exact (eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).2 (by rw [mul_comm]; exact hrel)

private lemma aInv_eq_a (n : ℕ) : (aInv n : ℚ) = a n := by
  have hc := congrArg (coeff n) invChebGF_eq_F
  simpa [invChebGF, a, F] using hc

private lemma fibGF_rel : (1 - X - X ^ 2) * fibGF = X := by
  ext n
  rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, coeff_X_mul_eq, coeff_X_pow_mul']
  rcases n with _ | _ | n
  · simp [fibGF, Nat.fib_zero]
  · simp [fibGF, Nat.fib_zero, Nat.fib_one]
  · simp only [show 1 ≤ n + 2 by omega, show 2 ≤ n + 2 by omega, ↓reduceIte,
      show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
      fibGF, coeff_mk, coeff_X, show n + 2 ≠ 1 by omega, Nat.fib_add_two]
    push_cast
    ring

private lemma tSeries_const : constantCoeff tSeries = 0 := by
  simp [tSeries]

private lemma S_mul_invChebGF_eq_fib_subst :
    S * invChebGF = fibGF.subst tSeries := by
  have ht : HasSubst tSeries := .of_constantCoeff_zero' tSeries_const
  have hsub := congrArg (substAlgHom ht) fibGF_rel
  simp only [map_mul, map_sub, map_one, map_pow, substAlgHom_X, coe_substAlgHom] at hsub
  have heq : (1 - tSeries - tSeries ^ 2) * (S * invChebGF) =
      (1 - tSeries - tSeries ^ 2) * fibGF.subst tSeries := by
    rw [hsub]
    linear_combination S_fib_invChebGF
  exact mul_left_cancel₀ (nz_of_const_ne_zero (by simp [tSeries_const])) heq

private lemma invChebGF_eq_catalan :
    invChebGF = S⁻¹ * fibGF.subst (X * catalanGF.subst (X ^ 2)) := by
  change invChebGF = S⁻¹ * fibGF.subst tSeries
  rw [← S_mul_invChebGF_eq_fib_subst, ← mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [S_const]),
    one_mul]

private lemma subst_X_id (P : PowerSeries ℚ) : P.subst X = P := by
  ext n
  have hx : HasSubst (X : PowerSeries ℚ) := .of_constantCoeff_zero' (by simp)
  rw [PowerSeries.coeff_subst' hx]
  simp only [smul_eq_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [finsum_eq_single _ n]
  · simp
  · intro d hd
    have hne : n ≠ d := Ne.symm hd
    simp [hne]

private lemma cheb_quad_root {v w : PowerSeries ℚ}
    (hv_rel : (1 + X ^ 2) * v = X) (hw_quad : w = v * (1 + w ^ 2)) : w = X := by
  have hw' : (1 + X ^ 2) * w = X * (1 + w ^ 2) := by
    calc
      (1 + X ^ 2) * w = (1 + X ^ 2) * (v * (1 + w ^ 2)) := congrArg ((1 + X ^ 2) * ·) hw_quad
      _ = ((1 + X ^ 2) * v) * (1 + w ^ 2) := (mul_assoc _ _ _).symm
      _ = X * (1 + w ^ 2) := by rw [hv_rel]
  have hfac : (1 - X * w) * (w - X) = 0 := by
    linear_combination hw'
  have hnz : (1 - X * w : PowerSeries ℚ) ≠ 0 :=
    nz_of_const_ne_zero (by simp)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hnz)

private lemma cheb_inversion :
    (1 - X ^ 2) * (1 + X ^ 2)⁻¹ * invChebGF.subst (X * (1 + X ^ 2)⁻¹) = fibGF := by
  generalize hv_eq : (X * (1 + X ^ 2)⁻¹ : PowerSeries ℚ) = v
  have hv_const : constantCoeff v = 0 := by rw [← hv_eq]; simp
  have hv : HasSubst v := .of_constantCoeff_zero' hv_const
  have h1pX2 : (1 + X ^ 2 : PowerSeries ℚ) * (1 + X ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hv_rel : (1 + X ^ 2) * v = X := by
    rw [← hv_eq, ← mul_assoc, mul_comm (1 + X ^ 2) X, mul_assoc, h1pX2, mul_one]
  have hw_quad : tSeries.subst v = v * (1 + (tSeries.subst v) ^ 2) := by
    have h := congrArg (substAlgHom hv) tSeries_quad
    simp only [map_mul, map_add, map_one, map_pow, substAlgHom_X, coe_substAlgHom] at h
    exact h
  have hw_eq_X : tSeries.subst v = X := cheb_quad_root hv_rel hw_quad
  have hS_sub : S.subst v = (1 - X ^ 2) * (1 + X ^ 2)⁻¹ := by
    have h := congrArg (substAlgHom hv) S_eq_one_sub_two_X_t
    simp only [map_sub, map_one, map_mul, map_ofNat, substAlgHom_X, coe_substAlgHom] at h
    rw [hw_eq_X] at h
    have hmul : (1 + X ^ 2) * S.subst v = 1 - X ^ 2 := by
      calc
        (1 + X ^ 2) * S.subst v = (1 + X ^ 2) * (1 - 2 * v * X) := by rw [h]
        _ = 1 + X ^ 2 - 2 * ((1 + X ^ 2) * v) * X := by ring
        _ = 1 + X ^ 2 - 2 * X * X := by rw [hv_rel]
        _ = 1 - X ^ 2 := by ring
    calc
      S.subst v = (1 + X ^ 2)⁻¹ * ((1 + X ^ 2) * S.subst v) := by
        rw [← mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), one_mul]
      _ = (1 + X ^ 2)⁻¹ * (1 - X ^ 2) := by rw [hmul]
      _ = (1 - X ^ 2) * (1 + X ^ 2)⁻¹ := mul_comm _ _
  have hcomp := congrArg (substAlgHom hv) S_mul_invChebGF_eq_fib_subst
  simp only [map_mul, coe_substAlgHom] at hcomp
  rw [hS_sub] at hcomp
  have ht : HasSubst tSeries := .of_constantCoeff_zero' tSeries_const
  rw [PowerSeries.subst_comp_subst_apply ht hv fibGF, hw_eq_X, subst_X_id] at hcomp
  exact hcomp

private lemma coeff_S_odd (k : ℕ) : coeff (2 * k + 1) S = 0 := by
  rw [S_eq_one_sub_two_X_t, show (2 : PowerSeries ℚ) * X * tSeries =
    C 2 * (X ^ 2 * catalanGF.subst (X ^ 2)) by simp only [tSeries, map_ofNat]; ring,
    map_sub, coeff_one, coeff_C_mul, coeff_X_pow_mul']
  cases k with
  | zero => simp
  | succ k =>
    have hge : 2 ≤ 2 * (k + 1) + 1 := by omega
    simp only [hge, ↓reduceIte, show 2 * (k + 1) + 1 ≠ 0 by omega, zero_sub,
      show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega]
    rw [coeff_catalan_subst]
    simp

private lemma aInv_odd (k : ℕ) : aInv (2 * k + 1) = 5 ^ k := by
  set G : PowerSeries ℚ := X * (1 - 5 * X ^ 2)⁻¹
  set E : PowerSeries ℚ := invChebGF - G
  have h15 : (1 - 5 * X ^ 2 : PowerSeries ℚ) * (1 - 5 * X ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hG : (1 - 5 * X ^ 2) * G = X := by
    dsimp only [G]
    rw [← mul_assoc, mul_comm (1 - 5 * X ^ 2) X, mul_assoc, h15, mul_one]
  have hF : (1 - 9 * X ^ 2 + 20 * X ^ 4) * invChebGF = X - 4 * X ^ 3 + X ^ 2 * S := by
    rw [invChebGF_eq_F]
    have e := (eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 (rfl : F = F)
    rw [mul_comm]
    exact e
  have hE : (1 - 9 * X ^ 2 + 20 * X ^ 4) * E = X ^ 2 * S := by
    dsimp only [E]
    linear_combination hF - (1 - 4 * X ^ 2) * hG
  have hE_odd : ∀ j : ℕ, coeff (2 * j + 1) E = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have hc := congrArg (coeff (2 * j + 1)) hE
      rw [add_mul, sub_mul, one_mul, map_add, map_sub] at hc
      simp only [← map_ofNat C, mul_assoc, coeff_C_mul, coeff_X_pow_mul'] at hc
      rcases j with _ | _ | j
      · simp at hc
        exact hc
      · have hS1 : coeff 1 S = 0 := coeff_S_odd 0
        have ih0 := ih 0 (by omega)
        simp [hS1, ih0] at hc
        exact hc
      · have hge2 : 2 ≤ 2 * (j + 2) + 1 := by omega
        have hge4 : 4 ≤ 2 * (j + 2) + 1 := by omega
        simp only [hge2, hge4, ↓reduceIte,
          show 2 * (j + 2) + 1 - 2 = 2 * (j + 1) + 1 by omega,
          show 2 * (j + 2) + 1 - 4 = 2 * j + 1 by omega] at hc
        have ih1 := ih (j + 1) (by omega)
        have ih0 := ih j (by omega)
        have hSodd := coeff_S_odd (j + 1)
        rw [ih1, ih0, hSodd] at hc
        linarith
  have hG_odd : ∀ j : ℕ, coeff (2 * j + 1) G = (5 : ℚ) ^ j := by
    intro j
    induction j with
    | zero =>
      have hc := congrArg (coeff 1) hG
      rw [sub_mul, one_mul, map_sub] at hc
      simp only [← map_ofNat C, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_X] at hc
      simpa using hc
    | succ j ih =>
      have hc := congrArg (coeff (2 * (j + 1) + 1)) hG
      rw [sub_mul, one_mul, map_sub] at hc
      simp only [← map_ofNat C, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_X] at hc
      have hge2 : 2 ≤ 2 * (j + 1) + 1 := by omega
      have hne1 : 2 * (j + 1) + 1 ≠ 1 := by omega
      simp only [hge2, hne1, ↓reduceIte, show 2 * (j + 1) + 1 - 2 = 2 * j + 1 by omega] at hc
      rw [ih] at hc
      rw [pow_succ']
      linarith
  have hQ : (aInv (2 * k + 1) : ℚ) = ((5 ^ k : ℕ) : ℚ) := by
    have hdiff := hE_odd k
    dsimp only [E] at hdiff
    rw [map_sub, hG_odd k] at hdiff
    have heq : coeff (2 * k + 1) invChebGF = (5 : ℚ) ^ k := sub_eq_zero.mp hdiff
    simpa [invChebGF] using heq
  exact_mod_cast hQ

private lemma aInv_rec4 : ∀ n : ℕ, 4 ≤ n →
    ((n : ℚ) - 2) * (aInv n : ℚ) =
      (9 * (n : ℚ) - 22) * (aInv (n - 2) : ℚ) - 20 * ((n : ℚ) - 3) * (aInv (n - 4) : ℚ) := by
  intro n hn
  simp only [aInv_eq_a]
  exact kotesovec_a n hn

private lemma aInv_rec5 : ∀ n : ℕ, 5 ≤ n →
    (-(n : ℚ) + 2) * (aInv n : ℚ) + (-(n : ℚ) + 3) * (aInv (n - 1) : ℚ)
      + (9 * (n : ℚ) - 22) * (aInv (n - 2) : ℚ) + (9 * (n : ℚ) - 31) * (aInv (n - 3) : ℚ)
      + (-20 * (n : ℚ) + 60) * (aInv (n - 4) : ℚ)
      + (-20 * (n : ℚ) + 80) * (aInv (n - 5) : ℚ) = 0 := by
  intro n hn
  simp only [aInv_eq_a]
  exact parent_rec n hn

end A100095C2

theorem OMA.solution : type_of% @OMA.S_oeis_a100095_c2.main :=
  ⟨A100095C2.parent_rec,
   ⟨A100095C2.aInv_rec5, A100095C2.aInv_rec4⟩,
   ⟨A100095C2.aInv_eq_a, A100095C2.invChebGF_eq_catalan, A100095C2.cheb_inversion⟩,
   A100095C2.aInv_odd⟩
