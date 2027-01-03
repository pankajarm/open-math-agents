import OMAStatements.S_oeis_a025757_c2

/-!
# Proof of `oeis-a025757-c2`

- Part 1 (`parent_main`): Preserves the algebraic ODE / Euler-operator proof of Mathar's 4th-order
  recurrence from `proofs/oeis-a025757.lean` by `@ivillar` (PR 32905), `@Cameron-Lyons`, and
  `@mikkolaaks0` (latest shortening on main).
- Part 2 (`T_pow_four`, `vatalan4GF_mul_three_add_T`): Sets `F = PowerSeries.mk patalan4` and
  `T = 1 - 4 * F`, proves `(1 - 16*X) * D T = -4 * T` directly from the product definition of
  `patalan4`, deduces `T^4 = 1 - 16*X`, and checks `(1 - F) * vatalan4GF = 1` directly from the
  INVERT recurrence of `vatalan4`, yielding `vatalan4GF * (3 + T) = 4` and Mathar's recurrence
  for `vatalan4`.
- Part 3 (`langTri_eq_coeff_F_pow`, `langTri_row_sum`): Proves `langTri n m = coeff n (F ^ m)`
  for all `n ≥ 1` and `m ≥ 1` via `(1 - 16*X) * D (F ^ m) = m * F ^ (m - 1) - 4 * m * F ^ m`,
  then sums over `m = 1..n` using `vatalan4GF * (1 - F) = 1` to obtain Lang's row-sum identity
  and the initial values `1, 1, 7, 69, 783`.

Credit: `@pankajarm`; extending `oeis-a025757` by `@ivillar` (statement PR 29070, first proof
PR 32905), `@Cameron-Lyons`, and `@mikkolaaks0` (proof shortenings on main).
-/

namespace A025757C2

open PowerSeries OMA.S_oeis_a025757_c2

private noncomputable abbrev D := d⁄dX ℚ

private lemma parent_main :
    ∀ T G : ℚ⟦X⟧, T ^ 4 = 1 - 16 * X → coeff 0 T = 1 → G * (3 + T) = 4 →
      ∀ n : ℕ, 4 ≤ n →
        (10 * (n : ℚ) - 15 * (n : ℚ) ^ 2 + 5 * (n : ℚ) ^ 3) * coeff n G
          + (1200 - 2278 * (n : ℚ) + 1317 * (n : ℚ) ^ 2 - 239 * (n : ℚ) ^ 3) * coeff (n - 1) G
          + (-69360 + 80424 * (n : ℚ) - 30456 * (n : ℚ) ^ 2 + 3792 * (n : ℚ) ^ 3) * coeff (n - 2) G
          + (859680 - 735184 * (n : ℚ) + 208896 * (n : ℚ) ^ 2 - 19712 * (n : ℚ) ^ 3) * coeff (n - 3) G
          + (174720 - 150272 * (n : ℚ) + 43008 * (n : ℚ) ^ 2 - 4096 * (n : ℚ) ^ 3) * coeff (n - 4) G = 0 := by
  intro T G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have e1 : (80 + 16 * X) * G = 108 - 36 * T + 12 * T ^ 2 - 4 * T ^ 3 := by
    linear_combination (27 - 9 * T + 3 * T ^ 2 - T ^ 3) * h2 + G * h1
  have t1 := congrArg (d⁄dX ℚ) e1
  have t2 := congrArg (d⁄dX ℚ) h1
  simp [← map_ofNat C] at t1 t2
  simp only [map_ofNat] at t1 t2
  have e2 : (4 - 64 * X) * d⁄dX ℚ T = -16 * T := by
    linear_combination T * t2 - 4 * d⁄dX ℚ T * h1
  have e3 :
      (400 - 6240 * X - 2544 * X ^ 2 - 256 * X ^ 3) * d⁄dX ℚ G =
      -108 + 1728 * X + (756 - 432 * X) * T + (-492 + 96 * X) * T ^ 2 + (244 - 16 * X) * T ^ 3 := by
    linear_combination (5 - 79 * X - 16 * X ^ 2) * t1 + (-45 - 9 * X + (30 + 6 * X) * T - (15
      + 3 * X) * T ^ 2) * e2 + (-1 + 16 * X) * e1
  have t3 := congrArg (d⁄dX ℚ) e3
  simp [← map_ofNat C] at t3
  simp only [map_ofNat] at t3
  have e4 :
      (2000 - 62800 * X + 473840 * X ^ 2 + 299536 * X ^ 3 + 60928 * X ^ 4
        + 4096 * X ^ 5) * d⁄dX ℚ (d⁄dX ℚ G) =
      216 - 6912 * X + 55296 * X ^ 2 + (41688 + 42336 * X - 12096 * X ^ 2) * T + (-18216
        - 23616 * X + 2304 * X ^ 2) * T ^ 2 + (4312 + 9760 * X - 320 * X ^ 2) * T ^ 3 := by
    linear_combination (5 - 79 * X - 16 * X ^ 2) * t3 + (78 + 48 * X) * e3 + (945 - 351 * X
      - 108 * X ^ 2 + (-1230 - 6 * X + 48 * X ^ 2) * T + (915 + 123 * X
      - 12 * X ^ 2) * T ^ 2) * e2
  have t4 := congrArg (d⁄dX ℚ) e4
  simp [← map_ofNat C] at t4
  simp only [map_ofNat] at t4
  have key :
      -480 * G + 880 * d⁄dX ℚ (X * G) - 480 * d⁄dX ℚ (X * d⁄dX ℚ (X * G))
        + 80 * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))) + 19200 * (X * G)
        - 36448 * (X * d⁄dX ℚ (X * G)) + 21072 * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))
        - 3824 * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) - 249600 * (X * (X * G))
        + 494208 * (X * (X * d⁄dX ℚ (X * G)))
        - 305280 * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))
        + 60672 * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))
        + 1075200 * (X * (X * (X * G))) - 2178304 * (X * (X * (X * d⁄dX ℚ (X * G))))
        + 1449984 * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))
        - 315392 * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))
        + 6144 * (X * (X * (X * (X * G)))) - 45056 * (X * (X * (X * (X * d⁄dX ℚ (X * G)))))
        + 98304 * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))
        - 65536 * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))) =
      41472 * X ^ 3 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    refine mul_left_cancel₀ (a := (25 + 10 * X + X ^ 2 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    linear_combination (X ^ 3 - 16 * X ^ 4) * t4 + 8 * X ^ 3 * e4 + (192 * X ^ 3
      + 816 * X ^ 4) * e3 + (10422 * X ^ 3 + 10584 * X ^ 4 - 3024 * X ^ 5 + (-9108 * X ^ 3
      - 11808 * X ^ 4 + 1152 * X ^ 5) * T + (3234 * X ^ 3 + 7320 * X ^ 4
      - 240 * X ^ 5) * T ^ 2) * e2 + (9840 * X ^ 3 + 48 * X ^ 4 - 384 * X ^ 5) * e1
  have := congrArg (coeff (m + 4)) key
  simp [← map_ofNat C, coeff_derivative, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination (1 / 16 : ℚ) * this

private noncomputable def F : ℚ⟦X⟧ := PowerSeries.mk patalan4

private noncomputable def T0 : ℚ⟦X⟧ := 1 - 4 * F

private lemma patalan4_zero : patalan4 0 = 0 := by simp [patalan4]

private lemma patalan4_one : patalan4 1 = 1 := by simp [patalan4]

private lemma patalan4_step (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℚ) + 1) * patalan4 (n + 1) = (16 * (n : ℚ) - 4) * patalan4 n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : k + 1 ≠ 0 := by omega
  have h2 : k + 1 + 1 ≠ 0 := by omega
  simp only [patalan4, h1, h2, ↓reduceIte, show k + 1 + 1 - 1 = k + 1 by omega,
    show k + 1 - 1 = k by omega, Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
  push_cast
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℚ) + 1 + 1) ≠ 0 := by positivity
  field_simp
  ring

private lemma coeff_X_mul_eq (n : ℕ) (P : ℚ⟦X⟧) :
    coeff n (X * P) = if 1 ≤ n then coeff (n - 1) P else 0 := by
  simpa only [pow_one] using coeff_X_pow_mul' P 1 n

private lemma F_ode : (1 - 16 * X) * D F = 1 - 4 * F := by
  ext n
  rw [sub_mul, one_mul, map_sub, map_sub]
  simp only [← map_ofNat C, mul_assoc, coeff_C_mul, coeff_X_mul_eq, D, coeff_derivative]
  cases n with
  | zero =>
    simp [F, patalan4_zero, patalan4_one]
  | succ n =>
    simp only [show 1 ≤ n + 1 by omega, ↓reduceIte, show n + 1 - 1 = n by omega,
      coeff_one, show n + 1 ≠ 0 by omega, zero_sub, F, coeff_mk]
    have hstep := patalan4_step (n + 1) (by omega)
    push_cast at hstep ⊢
    linarith

private lemma D_eq_zero_imp (P : ℚ⟦X⟧) (hD : D P = 0) : P = C (constantCoeff P) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have hc := congrArg (coeff n) hD
    rw [coeff_derivative, map_zero] at hc
    have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hzero : coeff (n + 1) P = 0 := (mul_eq_zero.mp hc).resolve_right hne
    rw [hzero, coeff_C]
    simp

private lemma T0_const : coeff 0 T0 = 1 := by
  simp [T0, F, patalan4_zero]

private lemma T0_pow_four : T0 ^ 4 = 1 - 16 * X := by
  have hT_ode : (1 - 16 * X) * D T0 = -4 * T0 := by
    have hD : D T0 = -4 * D F := by
      simp [T0, D, ← map_ofNat C]
    rw [hD, T0]
    linear_combination -4 * F_ode
  set U : ℚ⟦X⟧ := (1 - 16 * X : ℚ⟦X⟧)⁻¹
  have hU : (1 - 16 * X) * U = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat C])
  have dU := congrArg D hU
  simp [D, ← map_ofNat C, Derivation.leibniz] at dU
  simp only [map_ofNat] at dU
  have hD_prod : (1 - 16 * X) * D (T0 ^ 4 * U) = 0 := by
    have hleib : D (T0 ^ 4 * U) = 4 * T0 ^ 3 * D T0 * U + T0 ^ 4 * D U := by
      simp [D, Derivation.leibniz]
      ring
    rw [hleib]
    linear_combination 4 * T0 ^ 3 * U * hT_ode + T0 ^ 4 * dU
  have hD0 : D (T0 ^ 4 * U) = 0 := by
    apply mul_left_cancel₀ (a := (1 - 16 * X : ℚ⟦X⟧))
    · exact ne_of_apply_ne constantCoeff (by simp [← map_ofNat C])
    · simpa using hD_prod
  have hC := D_eq_zero_imp (T0 ^ 4 * U) hD0
  have hconst : constantCoeff (T0 ^ 4 * U) = 1 := by
    have hU0 : constantCoeff U = 1 := by
      have := congrArg constantCoeff hU
      simpa [← map_ofNat C] using this
    have hT0 : constantCoeff T0 = 1 := by
      rw [← coeff_zero_eq_constantCoeff]
      exact T0_const
    simp [map_mul, map_pow, hT0, hU0]
  rw [hconst, map_one] at hC
  calc
    T0 ^ 4 = T0 ^ 4 * ((1 - 16 * X) * U) := by rw [hU, mul_one]
    _ = (1 - 16 * X) * (T0 ^ 4 * U) := by ring
    _ = 1 - 16 * X := by rw [hC, mul_one]

private lemma vatalan4GF_mul_one_sub_F : vatalan4GF * (1 - F) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i vatalan4GF * coeff j F)]
  cases n with
  | zero =>
    simp [vatalan4GF, F, vatalan4, patalan4_zero]
  | succ n =>
    simp only [coeff_one, show n + 1 ≠ 0 by omega, ↓reduceIte, vatalan4GF, F, coeff_mk]
    rw [Finset.sum_range_succ, Nat.sub_self, patalan4_zero, mul_zero, add_zero]
    have hrec : vatalan4 (n + 1) =
        ∑ k ∈ Finset.range (n + 1), patalan4 (k + 1) * vatalan4 (n - k) := by
      rw [vatalan4, Fin.sum_univ_eq_sum_range (fun k => patalan4 (k + 1) * vatalan4 (n - k))]
    have hsum :
        ∑ i ∈ Finset.range (n + 1), vatalan4 i * patalan4 (n + 1 - i) =
          ∑ k ∈ Finset.range (n + 1), patalan4 (k + 1) * vatalan4 (n - k) := by
      refine Finset.sum_nbij (fun i => n - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
        dsimp only at h
        omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨n - k, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
      · intro i hi
        simp only [Finset.mem_range] at hi
        rw [show n - i + 1 = n + 1 - i by omega, show n - (n - i) = i by omega, mul_comm]
    rw [hsum, ← hrec, sub_self]

private lemma vatalan4GF_mul_three_add_T0 : vatalan4GF * (3 + T0) = 4 := by
  have h1 : 3 + T0 = 4 * (1 - F) := by
    rw [T0]
    ring
  rw [h1, ← mul_assoc, mul_comm vatalan4GF 4, mul_assoc, vatalan4GF_mul_one_sub_F, mul_one]

private lemma vatalan4_rec :
    ∀ n : ℕ, 4 ≤ n →
      (10 * (n : ℚ) - 15 * (n : ℚ) ^ 2 + 5 * (n : ℚ) ^ 3) * vatalan4 n
        + (1200 - 2278 * (n : ℚ) + 1317 * (n : ℚ) ^ 2 - 239 * (n : ℚ) ^ 3) * vatalan4 (n - 1)
        + (-69360 + 80424 * (n : ℚ) - 30456 * (n : ℚ) ^ 2 + 3792 * (n : ℚ) ^ 3) * vatalan4 (n - 2)
        + (859680 - 735184 * (n : ℚ) + 208896 * (n : ℚ) ^ 2 - 19712 * (n : ℚ) ^ 3) * vatalan4 (n - 3)
        + (174720 - 150272 * (n : ℚ) + 43008 * (n : ℚ) ^ 2 - 4096 * (n : ℚ) ^ 3) * vatalan4 (n - 4) = 0 := by
  intro n hn
  have h := parent_main T0 vatalan4GF T0_pow_four T0_const vatalan4GF_mul_three_add_T0 n hn
  simpa [vatalan4GF] using h

private lemma coeff_F_pow_zero_of_lt (m n : ℕ) (h : n < m) : coeff n (F ^ m) = 0 := by
  have hF0 : constantCoeff F = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    simp [F, patalan4_zero]
  obtain ⟨B, hB⟩ := PowerSeries.X_dvd_iff.mpr hF0
  rw [hB, mul_pow, coeff_X_pow_mul']
  simp [show ¬ m ≤ n by omega]

private lemma F_pow_ode (m : ℕ) (hm : 1 ≤ m) :
    (1 - 16 * X) * D (F ^ m) = C (m : ℚ) * F ^ (m - 1) - C (4 * (m : ℚ)) * F ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hD : D (F ^ (k + 1)) = C (((k + 1 : ℕ) : ℚ)) * F ^ k * D F := by
    simp [D, nsmul_eq_mul]
    ring
  rw [hD, show k + 1 - 1 = k by omega]
  have hmul : (1 - 16 * X) * (C (((k + 1 : ℕ) : ℚ)) * F ^ k * D F) =
      C (((k + 1 : ℕ) : ℚ)) * F ^ k * ((1 - 16 * X) * D F) := by ring
  rw [hmul, F_ode, map_mul, map_ofNat]
  rw [pow_succ]
  ring

private lemma langTri_eq_coeff_F_pow :
    ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 1 ≤ m → langTri n m = coeff n (F ^ m) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    cases n with
    | zero =>
      intro _ m hm
      rcases m with _ | _ | m
      · omega
      · simp [langTri, F, patalan4_one]
      · simp only [langTri]
        exact (coeff_F_pow_zero_of_lt (m + 2) 1 (by omega)).symm
    | succ n =>
      intro _ m hm
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
      by_cases hle : j + 1 ≤ n + 2
      · simp only [langTri, hle, ↓reduceIte]
        have hode := congrArg (coeff (n + 1)) (F_pow_ode (j + 1) (by omega))
        rw [sub_mul, one_mul, map_sub, map_sub] at hode
        simp only [← map_ofNat C, mul_assoc, coeff_C_mul, coeff_X_mul_eq, D, coeff_derivative,
          show 1 ≤ n + 1 by omega, ↓reduceIte, show n + 1 - 1 = n by omega,
          show j + 1 - 1 = j by omega] at hode
        have hih1 : langTri (n + 1) (j + 1) = coeff (n + 1) (F ^ (j + 1)) :=
          ih (by omega) (j + 1) (by omega)
        have hih0 : langTri (n + 1) j = coeff (n + 1) (F ^ j) := by
          cases j with
          | zero =>
            simp [langTri, coeff_one]
          | succ j =>
            exact ih (by omega) (j + 1) (by omega)
        rw [hih1, hih0]
        have hne : ((n + 2 : ℚ)) ≠ 0 := by positivity
        apply mul_left_cancel₀ hne
        have hmul :
            (n + 2 : ℚ) *
              (4 * (4 * (n + 1 : ℚ) - ((j : ℚ) + 1)) * coeff (n + 1) (F ^ (j + 1)) / (n + 2 : ℚ) +
                ((j : ℚ) + 1) * coeff (n + 1) (F ^ j) / (n + 2 : ℚ)) =
              4 * (4 * (n + 1 : ℚ) - ((j : ℚ) + 1)) * coeff (n + 1) (F ^ (j + 1)) +
                ((j : ℚ) + 1) * coeff (n + 1) (F ^ j) := by
          field_simp
        rw [hmul]
        push_cast at hode ⊢
        linarith
      · simp only [langTri, hle, ↓reduceIte]
        exact (coeff_F_pow_zero_of_lt (j + 1) (n + 2) (by omega)).symm

private lemma langTri_row_sum (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, langTri n m = vatalan4 n := by
  have hsum_eq : ∑ m ∈ Finset.Icc 1 n, langTri n m =
      ∑ m ∈ Finset.Icc 1 n, coeff n (F ^ m) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    exact langTri_eq_coeff_F_pow n hn m (Finset.mem_Icc.mp hm).1
  rw [hsum_eq]
  have hgeom : (1 - F) * (∑ m ∈ Finset.range (n + 1), F ^ m) = 1 - F ^ (n + 1) := by
    have h := geom_sum_mul F (n + 1)
    linear_combination -h
  have hG : vatalan4GF - ∑ m ∈ Finset.range (n + 1), F ^ m = vatalan4GF * F ^ (n + 1) := by
    have h1 : (1 - F) * (vatalan4GF - ∑ m ∈ Finset.range (n + 1), F ^ m) =
        (1 - F) * (vatalan4GF * F ^ (n + 1)) := by
      have hvg := vatalan4GF_mul_one_sub_F
      linear_combination (1 - F ^ (n + 1)) * hvg - hgeom
    exact mul_left_cancel₀ (ne_of_apply_ne constantCoeff (by simp [F, patalan4_zero])) h1
  have hc := congrArg (coeff n) hG
  have hzero : coeff n (vatalan4GF * F ^ (n + 1)) = 0 := by
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i vatalan4GF * coeff j (F ^ (n + 1)))]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [coeff_F_pow_zero_of_lt (n + 1) (n - i) (by omega), mul_zero]
  rw [map_sub, map_sum, hzero] at hc
  have hv : coeff n vatalan4GF = ∑ m ∈ Finset.range (n + 1), coeff n (F ^ m) :=
    sub_eq_zero.mp hc
  have hrange : ∑ m ∈ Finset.range (n + 1), coeff n (F ^ m) =
      ∑ m ∈ Finset.Icc 1 n, coeff n (F ^ m) := by
    have h0 : coeff n (F ^ 0) = 0 := by
      rw [pow_zero, coeff_one]
      simp [show n ≠ 0 by omega]
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), h0, zero_add]
  rw [← hrange, ← hv]
  simp [vatalan4GF]

private lemma vatalan4_init :
    vatalan4 0 = 1 ∧ vatalan4 1 = 1 ∧ vatalan4 2 = 7 ∧ vatalan4 3 = 69 ∧ vatalan4 4 = 783 := by
  have hp1 : patalan4 1 = 1 := by simp [patalan4]
  have hp2 : patalan4 2 = 6 := by simp [patalan4]; norm_num
  have hp3 : patalan4 3 = 56 := by simp [patalan4, Finset.prod_range_succ, Nat.factorial]; norm_num
  have hp4 : patalan4 4 = 616 := by simp [patalan4, Finset.prod_range_succ, Nat.factorial]; norm_num
  have hv0 : vatalan4 0 = 1 := by simp [vatalan4]
  have hv1 : vatalan4 1 = 1 := by
    rw [vatalan4]; simp [hp1, hv0]
  have hv2 : vatalan4 2 = 7 := by
    rw [vatalan4]; simp [Fin.sum_univ_two, hp1, hp2, hv0, hv1]; norm_num
  have hv3 : vatalan4 3 = 69 := by
    rw [vatalan4]; simp [Fin.sum_univ_three, hp1, hp2, hp3, hv0, hv1, hv2]; norm_num
  have hv4 : vatalan4 4 = 783 := by
    rw [vatalan4]; simp [Fin.sum_univ_four, hp1, hp2, hp3, hp4, hv0, hv1, hv2, hv3]; norm_num
  exact ⟨hv0, hv1, hv2, hv3, hv4⟩

end A025757C2

theorem OMA.solution : type_of% @OMA.S_oeis_a025757_c2.main :=
  ⟨A025757C2.parent_main,
   A025757C2.vatalan4_rec,
   ⟨A025757C2.T0, A025757C2.T0_pow_four, A025757C2.T0_const, A025757C2.vatalan4GF_mul_three_add_T0⟩,
   ⟨A025757C2.langTri_row_sum, A025757C2.vatalan4_init⟩⟩
