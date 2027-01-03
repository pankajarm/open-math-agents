import OMAStatements.S_oeis_a073155_c2

/-!
# Proof of `oeis-a073155-c2`

- Part 1 (`parent_rec`): Mathar's fourth-order recurrence for the parent algebraic g.f.
  sequence `a`, adapted from `proofs/oeis-a073155.lean` (`@ivillar` PR 30132; shortened on
  main by `@kristianstoyl` PR 57729, `@PrimordialAA`, and `@mikkolaaks0`).
- Part 2 (`T073153_identities`): Unfolds `aLeft` via `Nat.strongRecOn` to prove
  `T073153 0 0 = 1`, `T073153 n 0 = aLeft n`, and the leftmost-column diagonal recurrence.
- Part 3 (`GLeft_quad`, `hanna_conv`): Derives `GLeft = 1 + X * ((1 + X) * GLeft)^2`
  coefficientwise from `T073153 n n = coeff n (GLeft^2)`, and extracts Hanna's self-convolution
  formula as coefficient `n + 1`.
- Part 4 (`T073153_eq_a`, `left_rec_int`): Completes the square
  `(1 - 2 * X * (1 + X)^2 * GLeft)^2 = R = S^2`, cancels the unit `1 - 2 * X * (1 + X)^2 * GLeft + S`
  to obtain `2 * X * (1 + X)^2 * GLeft = 1 - S`, multiplies by `X * (1 + X)^2` to equate
  `(T073153 n 0 : ℚ) = a n`, and transfers Mathar's recurrence directly to `T073153 n 0` in `ℤ`.

Credit: `@pankajarm`; extending `oeis-a073155` by `@ivillar` (statement PR 26274, first proof
PR 30132), `@kristianstoyl` (PR 57729), `@PrimordialAA` (earlier shortening on main), and
`@mikkolaaks0` (current proof on main).
-/

namespace A073155C2

open PowerSeries OMA.S_oeis_a073155_c2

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

private lemma parent_rec : ∀ n : ℕ, 4 ≤ n →
    ((n : ℚ) + 1) * a n + (-3 * (n : ℚ) + 4) * a (n - 1) + (-12 * (n : ℚ) + 14) * a (n - 2)
      + (-12 * (n : ℚ) + 22) * a (n - 3) + (-4 * (n : ℚ) + 10) * a (n - 4) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have q :
      C 4 * D A * X - C 12 * D A * X ^ 2 - C 48 * D A * X ^ 3 - C 48 * D A * X ^ 4
        - C 16 * D A * X ^ 5 - C 4 * A + C 28 * A * X + C 56 * A * X ^ 2 + C 40 * A * X ^ 3
        + C 8 * A * X ^ 4 =
      C 4 * X ^ 2 + C 12 * X ^ 3 := by
    refine mul_left_cancel₀ (a := (1 + 5 * X + 10 * X ^ 2 + 10 * X ^ 3 + 5 * X ^ 4 + X ^ 5 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (-X - 2 * X ^ 2 - X ^ 3)
      (A * (2 + 8 * X + 12 * X ^ 2 + 8 * X ^ 3 + 2 * X ^ 4) - (X + 2 * X ^ 2 + X ^ 3))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [S_sq, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination (-1) * h
  have c := congrArg (coeff (k + 6)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c

private lemma aLeft_zero : aLeft 0 = 1 := by
  rw [aLeft]

private lemma aLeft_succ (m : ℕ) :
    aLeft (m + 1) =
      (∑ j ∈ Finset.range (m + 1), aLeft j * aLeft (m - j)) +
      2 * (if 1 ≤ m then ∑ j ∈ Finset.range m, aLeft j * aLeft (m - 1 - j) else 0) +
      (if 2 ≤ m then ∑ j ∈ Finset.range (m - 1), aLeft j * aLeft (m - 2 - j) else 0) := by
  conv_lhs => rw [aLeft]
  rw [Fin.sum_univ_eq_sum_range (fun j => aLeft j * aLeft (m - j)),
    Fin.sum_univ_eq_sum_range (fun j => aLeft j * aLeft (m - 1 - j)),
    Fin.sum_univ_eq_sum_range (fun j => aLeft j * aLeft (m - 2 - j))]

private lemma T073153_col0 (n : ℕ) : T073153 n 0 = aLeft n := by
  simp [T073153, aLeft_zero]

private lemma T073153_zero_zero : T073153 0 0 = 1 := by
  rw [T073153_col0, aLeft_zero]

private lemma T073153_diag_rec (n : ℕ) (hn : 1 ≤ n) :
    T073153 n 0 = T073153 (n - 1) (n - 1) +
      2 * (if 2 ≤ n then T073153 (n - 2) (n - 2) else 0) +
      (if 3 ≤ n then T073153 (n - 3) (n - 3) else 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [T073153_col0, aLeft_succ]
  simp only [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega,
    show m + 1 - 3 = m - 2 by omega]
  have h0 : ∑ j ∈ Finset.range (m + 1), aLeft j * aLeft (m - j) = T073153 m m := rfl
  have h1 : (if 1 ≤ m then ∑ j ∈ Finset.range m, aLeft j * aLeft (m - 1 - j) else 0) =
      if 2 ≤ m + 1 then T073153 (m - 1) (m - 1) else 0 := by
    by_cases hm : 1 ≤ m
    · have hm2 : 2 ≤ m + 1 := by omega
      simp only [hm, hm2, ↓reduceIte, T073153, show m - 1 + 1 = m by omega]
    · have hm2 : ¬ (2 ≤ m + 1) := by omega
      simp only [hm, hm2, ↓reduceIte]
  have h2 : (if 2 ≤ m then ∑ j ∈ Finset.range (m - 1), aLeft j * aLeft (m - 2 - j) else 0) =
      if 3 ≤ m + 1 then T073153 (m - 2) (m - 2) else 0 := by
    by_cases hm : 2 ≤ m
    · have hm3 : 3 ≤ m + 1 := by omega
      simp only [hm, hm3, ↓reduceIte, T073153, show m - 2 + 1 = m - 1 by omega]
    · have hm3 : ¬ (3 ≤ m + 1) := by omega
      simp only [hm, hm3, ↓reduceIte]
  rw [h0, h1, h2]

private lemma coeff_GLeft_sq (m : ℕ) :
    coeff m (GLeft ^ 2) = (T073153 m m : ℚ) := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [GLeft, coeff_mk, T073153_col0]
  simp [T073153]

private lemma GLeft_quad : GLeft = 1 + X * ((1 + X) * GLeft) ^ 2 := by
  have h2 : (2 : ℚ⟦X⟧) = C 2 := (map_ofNat (C (R := ℚ)) 2).symm
  have hr : 1 + X * ((1 + X) * GLeft) ^ 2 =
      1 + X * GLeft ^ 2 + C 2 * (X ^ 2 * GLeft ^ 2) + X ^ 3 * GLeft ^ 2 := by
    rw [← h2]; ring
  ext n
  rw [hr]
  cases n with
  | zero =>
    simp [GLeft, T073153_zero_zero]
  | succ m =>
    have hrec := T073153_diag_rec (m + 1) (by omega)
    have hrecQ : (T073153 (m + 1) 0 : ℚ) =
        (T073153 m m : ℚ) +
        2 * (if 2 ≤ m + 1 then (T073153 (m - 1) (m - 1) : ℚ) else 0) +
        (if 3 ≤ m + 1 then (T073153 (m - 2) (m - 2) : ℚ) else 0) := by
      have h1 : ((if 2 ≤ m + 1 then T073153 (m - 1) (m - 1) else 0 : ℕ) : ℚ) =
          if 2 ≤ m + 1 then (T073153 (m - 1) (m - 1) : ℚ) else 0 := by split_ifs <;> simp
      have h2' : ((if 3 ≤ m + 1 then T073153 (m - 2) (m - 2) else 0 : ℕ) : ℚ) =
          if 3 ≤ m + 1 then (T073153 (m - 2) (m - 2) : ℚ) else 0 := by split_ifs <;> simp
      have hcast : (T073153 (m + 1) 0 : ℚ) =
          ((T073153 (m + 1 - 1) (m + 1 - 1) +
            2 * (if 2 ≤ m + 1 then T073153 (m + 1 - 2) (m + 1 - 2) else 0) +
            (if 3 ≤ m + 1 then T073153 (m + 1 - 3) (m + 1 - 3) else 0) : ℕ) : ℚ) := by
        exact_mod_cast hrec
      simp only [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega,
        show m + 1 - 3 = m - 2 by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        h1, h2'] at hcast
      exact hcast
    conv_lhs => simp only [GLeft, coeff_mk]
    simp only [map_add, coeff_one, coeff_succ_X_mul, coeff_C_mul,
      coeff_X_pow_mul', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
    rw [coeff_GLeft_sq m]
    have hc2 : (if 2 ≤ m + 1 then coeff (m + 1 - 2) (GLeft ^ 2) else 0) =
        if 2 ≤ m + 1 then (T073153 (m - 1) (m - 1) : ℚ) else 0 := by
      split_ifs with h
      · rw [show m + 1 - 2 = m - 1 by omega, coeff_GLeft_sq]
      · rfl
    have hc3 : (if 3 ≤ m + 1 then coeff (m + 1 - 3) (GLeft ^ 2) else 0) =
        if 3 ≤ m + 1 then (T073153 (m - 2) (m - 2) : ℚ) else 0 := by
      split_ifs with h
      · rw [show m + 1 - 3 = m - 2 by omega, coeff_GLeft_sq]
      · rfl
    rw [hc2, hc3, hrecQ]

private lemma hanna_conv (n : ℕ) :
    T073153 (n + 1) 0 =
      ∑ k ∈ Finset.range (n + 1),
        (T073153 k 0 + if k = 0 then 0 else T073153 (k - 1) 0) *
        (T073153 (n - k) 0 + if n - k = 0 then 0 else T073153 (n - k - 1) 0) := by
  have hc := congrArg (coeff (n + 1)) GLeft_quad
  conv_lhs at hc => simp only [GLeft, coeff_mk]
  simp only [map_add, coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte, zero_add, coeff_succ_X_mul] at hc
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  have hterm : ∀ k : ℕ, coeff k ((1 + X) * GLeft) =
      (T073153 k 0 : ℚ) + if k = 0 then 0 else (T073153 (k - 1) 0 : ℚ) := by
    intro k
    rw [add_mul, one_mul, map_add]
    cases k with
    | zero => simp [GLeft]
    | succ j => simp [GLeft]
  have hsum : (T073153 (n + 1) 0 : ℚ) =
      ((∑ k ∈ Finset.range (n + 1),
        (T073153 k 0 + if k = 0 then 0 else T073153 (k - 1) 0) *
        (T073153 (n - k) 0 + if n - k = 0 then 0 else T073153 (n - k - 1) 0) : ℕ) : ℚ) := by
    rw [hc]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [hterm k, hterm (n - k)]
  exact_mod_cast hsum

private lemma GLeft_eq_parent :
    X ^ 2 * GLeft =
      ((X + 2 * X ^ 2 + X ^ 3 + (-X - 2 * X ^ 2 - X ^ 3) * S)
        * (2 + 8 * X + 12 * X ^ 2 + 8 * X ^ 3 + 2 * X ^ 4 : ℚ⟦X⟧)⁻¹) := by
  have hsq : (1 - 2 * X * (1 + X) ^ 2 * GLeft) ^ 2 = S ^ 2 := by
    rw [S_sq, R]
    have hq : GLeft - X * (1 + X) ^ 2 * GLeft ^ 2 = 1 := by
      linear_combination GLeft_quad
    calc
      (1 - 2 * X * (1 + X) ^ 2 * GLeft) ^ 2
          = 1 - 4 * X * (1 + X) ^ 2 * (GLeft - X * (1 + X) ^ 2 * GLeft ^ 2) := by ring
      _ = 1 - 4 * X * (1 + X) ^ 2 * 1 := by rw [hq]
      _ = 1 - 4 * X - 8 * X ^ 2 - 4 * X ^ 3 := by ring
  have hlin : 1 - 2 * X * (1 + X) ^ 2 * GLeft = S := by
    have hdiff : (1 - 2 * X * (1 + X) ^ 2 * GLeft + S) *
        (1 - 2 * X * (1 + X) ^ 2 * GLeft - S) = 0 := by
      linear_combination hsq
    have hunit : IsUnit (1 - 2 * X * (1 + X) ^ 2 * GLeft + S) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp [S_constantCoeff]
    have hzero : 1 - 2 * X * (1 + X) ^ 2 * GLeft - S = 0 :=
      hunit.mul_left_cancel (by simpa [mul_zero] using hdiff)
    exact sub_eq_zero.mp hzero
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).2
  calc
    X ^ 2 * GLeft * (2 + 8 * X + 12 * X ^ 2 + 8 * X ^ 3 + 2 * X ^ 4)
        = X * (1 + X) ^ 2 * (2 * X * (1 + X) ^ 2 * GLeft) := by ring
    _ = X * (1 + X) ^ 2 * (1 - S) := by
          have : 2 * X * (1 + X) ^ 2 * GLeft = 1 - S := by linear_combination -hlin
          rw [this]
    _ = X + 2 * X ^ 2 + X ^ 3 + (-X - 2 * X ^ 2 - X ^ 3) * S := by ring

private lemma T073153_eq_a (n : ℕ) : (T073153 n 0 : ℚ) = a n := by
  have hc := congrArg (coeff (n + 2)) GLeft_eq_parent
  rw [coeff_X_pow_mul'] at hc
  simpa [GLeft, a] using hc

private lemma left_rec_int (n : ℕ) (hn : 4 ≤ n) :
    ((n : ℤ) + 1) * (T073153 n 0 : ℤ) + (-3 * (n : ℤ) + 4) * (T073153 (n - 1) 0 : ℤ)
      + (-12 * (n : ℤ) + 14) * (T073153 (n - 2) 0 : ℤ)
      + (-12 * (n : ℤ) + 22) * (T073153 (n - 3) 0 : ℤ)
      + (-4 * (n : ℤ) + 10) * (T073153 (n - 4) 0 : ℤ) = 0 := by
  have hq := parent_rec n hn
  simp only [← T073153_eq_a] at hq
  exact_mod_cast hq

end A073155C2

theorem OMA.solution : type_of% @OMA.S_oeis_a073155_c2.main :=
  ⟨A073155C2.parent_rec,
   ⟨A073155C2.T073153_zero_zero, A073155C2.T073153_col0, A073155C2.T073153_diag_rec⟩,
   ⟨A073155C2.GLeft_quad, A073155C2.hanna_conv⟩,
   A073155C2.T073153_eq_a,
   A073155C2.left_rec_int⟩
