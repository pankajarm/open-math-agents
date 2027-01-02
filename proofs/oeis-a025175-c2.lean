import OMAStatements.S_oeis_a025175_c2

/-!
# Proof of `oeis-a025175-c2`

Proves:
1. `aJacobi n = ((1 + 2*X - 3*X^2)^(n + 1)).coeff n` via Cauchy product of
   `(1 + 3*X)^(n + 1) * (1 - X)^(n + 1)` in `Polynomial ℤ`.
2. The classical order-2 Jacobi recurrence for `aJacobi` via the polynomial derivative identity
   `[X^n] (X * g' - n * g) = 0` applied to `g = (-(n + 2) - 2*X - 3*n*X^2) * Q^n`.
3. Mathar's order-3 recurrence for `aJacobi` from `n * M(n) = J(n) - 2 * J(n - 1)`.
4. Parent ODE recurrence for `a`, initial agreement `a 0 = 1, a 1 = 4, a 2 = 3`, and strong
   induction yielding `(aJacobi n : ℚ) = a n` for all `n`.

Credit: `@pankajarm`; extending `oeis-a025175` by `@vivanpoddar` (statement, PR 17375),
`@pattie7703` (first proof, PR 19474), `@romechenko` (PR 47265), `@kristianstoyl` (PR 56621),
`@PrimordialAA`, and `@mikkolaaks0`.
-/

namespace A025175C2

open PowerSeries OMA.S_oeis_a025175_c2

private noncomputable abbrev D := d⁄dX ℚ

private lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

private lemma S_sq : S ^ 2 = R := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

private lemma S_constantCoeff : constantCoeff S = 1 := by
  have hR0 : (R - 1).constantCoeff = 0 := by simp [R]
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' hR0
  have hf : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).constantCoeff = 0 := by
    simp [PowerSeries.binomialSeries]
  have h0 := PowerSeries.constantCoeff_subst_eq_zero hR0
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) hf
  rw [← coe_substAlgHom u, map_sub, map_one, coe_substAlgHom u, ← S] at h0
  simp only [map_sub, map_one] at h0
  change constantCoeff S - 1 = 0 at h0
  linarith

private lemma parent_rec : ∀ n : ℕ, 3 ≤ n →
    ((n : ℚ) + 2) * a n + (-6 * (n : ℚ) - 6) * a (n - 1) + (24 * (n : ℚ) + 12) * a (n - 2)
      + (-32 * (n : ℚ) + 32) * a (n - 3) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have q :
      -C 12 * D A + C 72 * D A * X - C 288 * D A * X ^ 2 + C 384 * D A * X ^ 3 - C 144 * A * X =
      -C 24 * X := by
    refine mul_left_cancel₀ (a := (1 - 4 * X + 16 * X ^ 2 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (-1 + 2 * X)
      (A * (6 - 24 * X + 96 * X ^ 2) - (1 - 4 * X + 16 * X ^ 2))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [S_sq, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination h
  have c := congrArg (coeff (k + 4)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination -1 / 12 * c

private lemma aJacobi_eq_scaling (n : ℕ) :
    (aJacobi n : ℚ) = (4 : ℚ) ^ n * jacobiP11 n (1 / 2) := by
  unfold aJacobi jacobiP11
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : ((1 / 2 : ℚ) - 1) / 2 = (-1 : ℚ) / 4 := by norm_num
  have h2 : ((1 / 2 : ℚ) + 1) / 2 = (3 : ℚ) / 4 := by norm_num
  rw [h1, h2, div_pow, div_pow]
  have hpow : (4 : ℚ) ^ n = (4 : ℚ) ^ k * (4 : ℚ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [hpow]
  have hk0 : (4 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hnk0 : (4 : ℚ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hk0, hnk0]

private noncomputable def Qpoly : Polynomial ℤ :=
  1 + 2 * Polynomial.X - 3 * Polynomial.X ^ 2

private lemma coeff_one_add_mul_X_pow (c : ℤ) (m k : ℕ) :
    ((1 + Polynomial.C c * Polynomial.X) ^ m).coeff k =
      (m.choose k : ℤ) * c ^ k := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, mul_pow, ← map_pow, Polynomial.finsetSum_coeff,
    Polynomial.coeff_mul_natCast, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp [mul_comm]
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hk
    have hgt : m < k := by
      simp only [Finset.mem_range] at hk
      omega
    simp [Nat.choose_eq_zero_of_lt hgt]

private lemma aJacobi_eq_coeff_Qpoly (n : ℕ) :
    aJacobi n = (Qpoly ^ (n + 1)).coeff n := by
  set p1 : Polynomial ℤ := (1 + Polynomial.C (-1 : ℤ) * Polynomial.X) ^ (n + 1)
  set p2 : Polynomial ℤ := (1 + Polynomial.C (3 : ℤ) * Polynomial.X) ^ (n + 1)
  have hQ : Qpoly ^ (n + 1) = p1 * p2 := by
    unfold Qpoly p1 p2
    rw [← mul_pow]
    congr 1
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [hQ, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p1.coeff i * p2.coeff j)]
  unfold aJacobi p1 p2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_one_add_mul_X_pow, coeff_one_add_mul_X_pow]
  ring

private lemma coeff_X_mul_deriv_sub (g : Polynomial ℤ) (n : ℕ) :
    (Polynomial.X * Polynomial.derivative g - Polynomial.C (n : ℤ) * g).coeff n = 0 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  cases n with
  | zero =>
    simp
  | succ m =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

private lemma aJacobi_order2 (n : ℕ) (hn : 2 ≤ n) :
    (n : ℤ) * ((n : ℤ) + 2) * aJacobi n
      - 2 * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) * aJacobi (n - 1)
      + 16 * (n : ℤ) * ((n : ℤ) + 1) * aJacobi (n - 2) = 0 := by
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  set N : ℕ := m + 2
  set h : Polynomial ℤ :=
    Polynomial.C (-(N : ℤ) - 2) - 2 * Polynomial.X -
      Polynomial.C (3 * (N : ℤ)) * Polynomial.X ^ 2
  set g : Polynomial ℤ := h * Qpoly ^ N
  have hzero := coeff_X_mul_deriv_sub g N
  have hderivQ : Polynomial.derivative Qpoly = 2 - 6 * Polynomial.X := by
    unfold Qpoly
    simp [Polynomial.derivative_pow]
    ring
  have hderivh : Polynomial.derivative h =
      -2 - Polynomial.C (6 * (N : ℤ)) * Polynomial.X := by
    unfold h
    simp [Polynomial.derivative_pow]
    ring
  have hpow1 : Qpoly ^ (N + 1) = Qpoly ^ (m + 1) * Qpoly ^ 2 := by
    rw [← pow_add]
  have hpow0 : Qpoly ^ N = Qpoly ^ (m + 1) * Qpoly := by
    rw [← pow_succ]
  have hid :
      Polynomial.X * Polynomial.derivative g - Polynomial.C (N : ℤ) * g =
        Polynomial.C ((N : ℤ) * ((N : ℤ) + 2)) * Qpoly ^ (N + 1)
          - Polynomial.C (2 * ((N : ℤ) + 1) * (2 * (N : ℤ) + 1)) * (Polynomial.X * Qpoly ^ N)
          + Polynomial.C (16 * (N : ℤ) * ((N : ℤ) + 1)) * (Polynomial.X ^ 2 * Qpoly ^ (m + 1)) := by
    have hdg : Polynomial.derivative g =
        Polynomial.derivative h * Qpoly ^ N +
          h * (Polynomial.C (N : ℤ) * Qpoly ^ (m + 1) * Polynomial.derivative Qpoly) := by
      unfold g
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
      have hNm : N - 1 = m + 1 := by omega
      rw [hNm]
    rw [hdg, hderivh, hderivQ]
    unfold g h
    rw [hpow1, hpow0]
    unfold Qpoly
    simp only [map_mul, map_add, map_sub, map_neg, map_ofNat, map_one]
    ring
  rw [hid] at hzero
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hzero
  have hX1 : (Polynomial.X * Qpoly ^ N).coeff N = (Qpoly ^ (m + 2)).coeff (m + 1) := by
    have : N = (m + 1) + 1 := by omega
    rw [this, Polynomial.coeff_X_mul]
  have hX2 : (Polynomial.X ^ 2 * Qpoly ^ (m + 1)).coeff N = (Qpoly ^ (m + 1)).coeff m := by
    rw [Polynomial.coeff_X_pow_mul']
    have hle : 2 ≤ N := by omega
    have hsub : N - 2 = m := by omega
    rw [if_pos hle, hsub]
  rw [hX1, hX2] at hzero
  have hm1 : N - 1 = m + 1 := by omega
  have hm2 : N - 2 = m := by omega
  rw [hm1, hm2, aJacobi_eq_coeff_Qpoly N, aJacobi_eq_coeff_Qpoly (m + 1),
    aJacobi_eq_coeff_Qpoly m]
  exact hzero

private lemma aJacobi_mathar (n : ℕ) (hn : 3 ≤ n) :
    ((n : ℤ) + 2) * aJacobi n + (-6 * (n : ℤ) - 6) * aJacobi (n - 1)
      + (24 * (n : ℤ) + 12) * aJacobi (n - 2) + (-32 * (n : ℤ) + 32) * aJacobi (n - 3) = 0 := by
  have h1 := aJacobi_order2 n (by omega)
  have h2 := aJacobi_order2 (n - 1) (by omega)
  have hsub1 : n - 1 - 1 = n - 2 := by omega
  have hsub2 : n - 1 - 2 = n - 3 := by omega
  rw [hsub1, hsub2] at h2
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [hcast] at h2
  have hmul : (n : ℤ) *
      (((n : ℤ) + 2) * aJacobi n + (-6 * (n : ℤ) - 6) * aJacobi (n - 1)
        + (24 * (n : ℤ) + 12) * aJacobi (n - 2)
        + (-32 * (n : ℤ) + 32) * aJacobi (n - 3)) = 0 := by
    linear_combination h1 - 2 * h2
  have hn0 : (n : ℤ) ≠ 0 := by omega
  exact (mul_eq_zero.mp hmul).resolve_left hn0

private lemma a_init : a 0 = 1 ∧ a 1 = 4 ∧ a 2 = 3 := by
  have hs0 : coeff 0 S = 1 := by
    rw [coeff_zero_eq_constantCoeff, S_constantCoeff]
  have hsq : S * S = 1 - C 4 * X + C 16 * X ^ 2 := by
    rw [← sq, S_sq, R]
    simp only [map_ofNat]
  have hcS (n : ℕ) :
      ∑ k ∈ Finset.range (n + 1), coeff k S * coeff (n - k) S =
        coeff n (1 - C 4 * X + C 16 * X ^ 2) := by
    rw [← hsq, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i S * coeff j S)]
  have cs1 := hcS 1
  have cs2 := hcS 2
  have cs3 := hcS 3
  have cs4 := hcS 4
  simp [Finset.sum_range_succ, coeff_X_pow, coeff_one] at cs1 cs2 cs3 cs4
  simp only [← coeff_zero_eq_constantCoeff] at cs1 cs2 cs3 cs4
  rw [hs0] at cs1
  have hs1 : coeff 1 S = -2 := by linarith
  rw [hs0, hs1] at cs2
  have hs2 : coeff 2 S = 6 := by linarith
  rw [hs0, hs1, hs2] at cs3
  have hs3 : coeff 3 S = 12 := by linarith
  rw [hs0, hs1, hs2, hs3] at cs4
  have hs4 : coeff 4 S = 6 := by linarith
  set P := (6 - 24 * X + 96 * X ^ 2 : ℚ⟦X⟧)
  set A := (1 - 4 * X + 16 * X ^ 2 + (-1 + 2 * X) * S) * P⁻¹
  have hA : A * P = 1 - 4 * X + 16 * X ^ 2 + (-1 + 2 * X) * S := by
    unfold A
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [P, map_ofNat]), mul_one]
  have hAP (n : ℕ) :
      coeff n (C 6 * A - C 24 * (X * A) + C 96 * (X ^ 2 * A)) =
        coeff n (1 - C 4 * X + C 16 * X ^ 2 - S + C 2 * (X * S)) := by
    have heq : C 6 * A - C 24 * (X * A) + C 96 * (X ^ 2 * A) =
        1 - C 4 * X + C 16 * X ^ 2 - S + C 2 * (X * S) := by
      have : C 6 * A - C 24 * (X * A) + C 96 * (X ^ 2 * A) = A * P := by
        unfold P
        simp only [map_ofNat]
        ring
      rw [this, hA]
      simp only [map_ofNat]
      ring
    exact congrArg (coeff n) heq
  have ca0 := hAP 0
  have ca1 := hAP 1
  have ca2 := hAP 2
  have ca3 := hAP 3
  have ca4 := hAP 4
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_zero_X_mul,
    coeff_succ_X_mul, coeff_one, coeff_X, coeff_X_pow] at ca0 ca1 ca2 ca3 ca4
  norm_num [hs0, hs1, hs2, hs3, hs4] at ca0 ca1 ca2 ca3 ca4
  simp only [← coeff_zero_eq_constantCoeff] at ca0 ca1 ca2
  have hA0 : coeff 0 A = 0 := by linarith
  have hA1 : coeff 1 A = 0 := by linarith
  have hA2 : coeff 2 A = 1 := by linarith
  have hA3 : coeff 3 A = 4 := by linarith
  have hA4 : coeff 4 A = 3 := by linarith
  exact ⟨hA2, hA3, hA4⟩

private lemma aJacobi_eq_a (n : ℕ) : (aJacobi n : ℚ) = a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      rw [a_init.1]
      decide
    | 1 =>
      rw [a_init.2.1]
      decide
    | 2 =>
      rw [a_init.2.2]
      decide
    | m + 3 =>
      have hJ : (((m + 3 : ℕ) : ℚ) + 2) * (aJacobi (m + 3) : ℚ)
          + (-6 * ((m + 3 : ℕ) : ℚ) - 6) * (aJacobi (m + 2) : ℚ)
          + (24 * ((m + 3 : ℕ) : ℚ) + 12) * (aJacobi (m + 1) : ℚ)
          + (-32 * ((m + 3 : ℕ) : ℚ) + 32) * (aJacobi m : ℚ) = 0 := by
        have hZ := aJacobi_mathar (m + 3) (by omega)
        have hQ : ((((m + 3 : ℕ) : ℤ) + 2) * aJacobi (m + 3)
            + (-6 * ((m + 3 : ℕ) : ℤ) - 6) * aJacobi (m + 2)
            + (24 * ((m + 3 : ℕ) : ℤ) + 12) * aJacobi (m + 1)
            + (-32 * ((m + 3 : ℕ) : ℤ) + 32) * aJacobi m : ℚ) = 0 := by
          exact_mod_cast hZ
        push_cast at hQ ⊢
        linarith
      have hA := parent_rec (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      simp only [show m + 3 - 1 = m + 2 by omega,
        show m + 3 - 2 = m + 1 by omega,
        show m + 3 - 3 = m by omega] at hA
      rw [h2, h1, h0] at hJ
      have hdiff : (((m + 3 : ℕ) : ℚ) + 2) * ((aJacobi (m + 3) : ℚ) - a (m + 3)) = 0 := by
        linarith
      have hne : ((m + 3 : ℕ) : ℚ) + 2 ≠ 0 := by positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)

end A025175C2

theorem OMA.solution : type_of% @OMA.S_oeis_a025175_c2.main :=
  ⟨A025175C2.parent_rec, A025175C2.aJacobi_eq_scaling, A025175C2.aJacobi_order2,
    A025175C2.aJacobi_mathar, A025175C2.aJacobi_eq_a⟩
