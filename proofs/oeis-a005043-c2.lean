import OMAStatements.S_oeis_a005043_c2

/-!
# Proof of `oeis-a005043-c2`

- `recurrence` and `riordan_eq_B`: Adapted from `proofs/oeis-a005043.lean` (first proof PR 17262
  by `@romechenko`, shortened on main by `@Schnuffel356` in PR 175220, `@scipher888`, and
  `@Ixionnyu` in PR 384527), establishing Kurkov's identity `riordan n = trinomialCentral n - trinomialNext n` for `n > 0`
  and the exact integer recurrence `(k + 3) * R(k + 2) = (k + 1) * (2 * R(k + 1) + 3 * R(k))`.
- `bala_div_odd` and `bala_div_even`: Peter Bala's two divisibility conjectures `n ∣ R (2n + 1)`
  and `(2n - 1) ∣ R (2n)` for `n ≥ 1`, proved directly from the integer recurrence via the
  explicit coprimality witnesses `IsCoprime n (n + 1)` and `IsCoprime (2n - 1) (2n + 1)`.
- `a005773_eq_sum`: Reflection-principle identity `motzkinPrefixAt n h = T(n, h) - T(n, h + 2)`
  and telescoping sum over `h ∈ Finset.range (n + 1)`, proving
  `a005773 (n + 1) = trinomialCentral n + trinomialNext n` and hence Peter Bala's companion
  identity `riordan n = a005773 (n + 1) - 2 * trinomialNext n` for `n ≥ 1`.

Credit: `@pankajarm`; extending `oeis-a005043` by `@Dugongue` (statement, PR 11696),
`@romechenko` (first proof, PR 17262), `@Schnuffel356` (shortener, PR 175220),
`@scipher888` (shortener on main), and `@Ixionnyu` (shortener on main, PR 384527).
-/

namespace A005043C2

open Polynomial OMA.S_oeis_a005043_c2

private noncomputable def Q : ℤ[X] := 1 + X + X ^ 2

private noncomputable def B (n : ℕ) : ℤ[X] := (1 - X) * Q ^ n

private lemma B_recurrence (n : ℕ) :
    ((n : ℤ) + 3) * (B (n + 2)).coeff (n + 2) =
      ((n : ℤ) + 1) * (2 * (B (n + 1)).coeff (n + 1) + 3 * (B n).coeff n) := by
  let G := (-C ((n : ℤ) + 3) + C ((n : ℤ) + 1) * (X + X ^ 2) - C ((n : ℤ) + 2) * X ^ 3) *
    Q ^ (n + 1)
  have cert : X * derivative G - C ((n : ℤ) + 2) * G =
      C ((n : ℤ) + 2) * (C ((n : ℤ) + 3) * B (n + 2) -
        C ((n : ℤ) + 1) * (C 2 * (X * B (n + 1)) + C 3 * (X ^ 2 * B n))) := by
    unfold G B
    rw [derivative_mul, derivative_pow_succ]
    simp only [derivative_sub, derivative_add, derivative_mul, derivative_neg,
      derivative_C, derivative_X, derivative_pow, Q, derivative_one, Nat.cast_ofNat,
      pow_add]
    simp only [map_add, map_one, map_ofNat, map_natCast]
    ring
  have h := congrArg (fun p : ℤ[X] => p.coeff (n + 2)) cert
  rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul, coeff_C_mul, coeff_sub,
    coeff_C_mul, coeff_C_mul, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_X_pow_mul] at h
  push_cast at h
  apply mul_left_cancel₀ (show (n : ℤ) + 2 ≠ 0 by omega)
  linear_combination -h

private lemma riordan_eq_B (n : ℕ) : riordan n = ((B n).coeff n : ℚ) := by
  induction n using Nat.twoStepInduction with
  | more n h g =>
    rw [riordan, h, g]
    have hr := B_recurrence n
    qify at hr
    field_simp
    linarith
  | _ => norm_num [riordan, B, Q, sub_mul, add_mul, coeff_X_mul, coeff_one]

private lemma parent_kurkov :
    ∀ n : ℕ, 0 < n → riordan n = ((trinomialCentral n - trinomialNext n : ℤ) : ℚ) := by
  rintro (_ | n) hn
  · omega
  rw [riordan_eq_B]
  simp [B, Q, sub_mul, coeff_X_mul, trinomialCentral, trinomialNext]

private lemma riordan_nonneg (n : ℕ) : 0 ≤ riordan n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [riordan]
  | one => simp [riordan]
  | more n h0 h1 =>
    rw [riordan]
    positivity

private lemma B_coeff_nonneg (n : ℕ) : 0 ≤ (B n).coeff n := by
  have h := riordan_nonneg n
  rw [riordan_eq_B] at h
  exact_mod_cast h

private lemma bala_divisibility :
    ∃ R : ℕ → ℕ,
      (∀ n : ℕ, riordan n = (R n : ℚ)) ∧
      (∀ n : ℕ, 1 ≤ n → n ∣ R (2 * n + 1)) ∧
      (∀ n : ℕ, 1 ≤ n → (2 * n - 1) ∣ R (2 * n)) := by
  refine ⟨fun n => ((B n).coeff n).toNat, ?_, ?_, ?_⟩
  · intro n
    rw [riordan_eq_B]
    have hnn := B_coeff_nonneg n
    have hcast : (((B n).coeff n).toNat : ℤ) = (B n).coeff n := Int.toNat_of_nonneg hnn
    exact_mod_cast hcast.symm
  · intro n hn
    have hnn := B_coeff_nonneg (2 * n + 1)
    suffices h : (n : ℤ) ∣ (B (2 * n + 1)).coeff (2 * n + 1) by
      rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hnn]
      exact h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hr := B_recurrence (2 * m + 1)
    rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega] at hr
    have hr' : ((m : ℤ) + 2) * (B (2 * (m + 1) + 1)).coeff (2 * (m + 1) + 1) =
        ((m : ℤ) + 1) * (2 * (B (2 * m + 2)).coeff (2 * m + 2) +
          3 * (B (2 * m + 1)).coeff (2 * m + 1)) := by
      push_cast at hr ⊢
      linarith
    have hdvd : ((m : ℤ) + 1) ∣ ((m : ℤ) + 2) * (B (2 * (m + 1) + 1)).coeff (2 * (m + 1) + 1) :=
      ⟨2 * (B (2 * m + 2)).coeff (2 * m + 2) + 3 * (B (2 * m + 1)).coeff (2 * m + 1), hr'⟩
    have hcop : IsCoprime ((m : ℤ) + 1) ((m : ℤ) + 2) := ⟨-1, 1, by ring⟩
    simpa [Nat.cast_add, Nat.cast_one] using hcop.dvd_of_dvd_mul_left hdvd
  · intro n hn
    have hnn := B_coeff_nonneg (2 * n)
    suffices h : ((2 * n - 1 : ℕ) : ℤ) ∣ (B (2 * n)).coeff (2 * n) by
      rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hnn]
      exact h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hr := B_recurrence (2 * m)
    rw [show 2 * m + 2 = 2 * (m + 1) by omega] at hr
    have hdvd : (2 * (m : ℤ) + 1) ∣ (2 * (m : ℤ) + 3) * (B (2 * (m + 1))).coeff (2 * (m + 1)) :=
      ⟨2 * (B (2 * m + 1)).coeff (2 * m + 1) + 3 * (B (2 * m)).coeff (2 * m), by
        push_cast at hr ⊢; linarith⟩
    have hcop : IsCoprime (2 * (m : ℤ) + 1) (2 * (m : ℤ) + 3) := ⟨-(m : ℤ) - 2, (m : ℤ) + 1, by ring⟩
    have hcast : ((2 * (m + 1) - 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by
      have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [this]
      push_cast
      ring
    rw [hcast]
    exact hcop.dvd_of_dvd_mul_left hdvd

private lemma Q_pow_natDegree_le (n : ℕ) : (Q ^ n).natDegree ≤ 2 * n := by
  have hQ : Q.natDegree ≤ 2 := by
    unfold Q
    compute_degree!
  calc (Q ^ n).natDegree ≤ n * Q.natDegree := natDegree_pow_le
    _ ≤ n * 2 := Nat.mul_le_mul_left n hQ
    _ = 2 * n := Nat.mul_comm n 2

private lemma Q_pow_coeff_gt (n k : ℕ) (hk : 2 * n < k) : (Q ^ n).coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Q_pow_natDegree_le n) hk)

private lemma Q_pow_coeff_succ (n k : ℕ) :
    (Q ^ (n + 1)).coeff k =
      (Q ^ n).coeff k + (if 1 ≤ k then (Q ^ n).coeff (k - 1) else 0) +
        (if 2 ≤ k then (Q ^ n).coeff (k - 2) else 0) := by
  rw [pow_succ, show Q = 1 + X + X ^ 2 from rfl, mul_add, mul_add, mul_one, coeff_add, coeff_add]
  rcases k with _ | _ | k
  · simp
  · simp [coeff_mul_X_pow']
  · simp [coeff_mul_X_pow']

private lemma Q_pow_symm (n : ℕ) :
    ∀ k : ℕ, k ≤ 2 * n → (Q ^ n).coeff (2 * n - k) = (Q ^ n).coeff k := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    rfl
  | succ n ih =>
    intro k hk
    rw [Q_pow_coeff_succ, Q_pow_coeff_succ]
    have t0 : (Q ^ n).coeff (2 * (n + 1) - k) =
        (if 2 ≤ k then (Q ^ n).coeff (k - 2) else 0) := by
      by_cases h2 : 2 ≤ k
      · simp only [h2, ↓reduceIte]
        rw [show 2 * (n + 1) - k = 2 * n - (k - 2) by omega]
        exact ih (k - 2) (by omega)
      · simp only [h2, ↓reduceIte]
        exact Q_pow_coeff_gt n (2 * (n + 1) - k) (by omega)
    have t1 : (if 1 ≤ 2 * (n + 1) - k then (Q ^ n).coeff (2 * (n + 1) - k - 1) else 0) =
        (if 1 ≤ k then (Q ^ n).coeff (k - 1) else 0) := by
      by_cases h1 : 1 ≤ k
      · by_cases htop : k ≤ 2 * n + 1
        · simp only [h1, show 1 ≤ 2 * (n + 1) - k by omega, ↓reduceIte]
          rw [show 2 * (n + 1) - k - 1 = 2 * n - (k - 1) by omega]
          exact ih (k - 1) (by omega)
        · have hk2 : k = 2 * n + 2 := by omega
          subst hk2
          simp only [show ¬ (1 ≤ 2 * (n + 1) - (2 * n + 2)) by omega,
            show 1 ≤ 2 * n + 2 by omega, ↓reduceIte]
          exact (Q_pow_coeff_gt n (2 * n + 2 - 1) (by omega)).symm
      · have hk0 : k = 0 := by omega
        subst hk0
        simp only [show 1 ≤ 2 * (n + 1) - 0 by omega, show ¬ (1 ≤ 0) by omega, ↓reduceIte]
        exact Q_pow_coeff_gt n (2 * (n + 1) - 0 - 1) (by omega)
    have t2 : (if 2 ≤ 2 * (n + 1) - k then (Q ^ n).coeff (2 * (n + 1) - k - 2) else 0) =
        (Q ^ n).coeff k := by
      by_cases htop : k ≤ 2 * n
      · simp only [show 2 ≤ 2 * (n + 1) - k by omega, ↓reduceIte]
        rw [show 2 * (n + 1) - k - 2 = 2 * n - k by omega]
        exact ih k htop
      · simp only [show ¬ (2 ≤ 2 * (n + 1) - k) by omega, ↓reduceIte]
        exact (Q_pow_coeff_gt n k (by omega)).symm
    omega

private lemma motzkinPrefixAt_eq (n : ℕ) :
    ∀ h : ℕ, (motzkinPrefixAt n h : ℤ) =
      (Q ^ n).coeff (n + h) - (Q ^ n).coeff (n + h + 2) := by
  induction n with
  | zero =>
    intro h
    rcases h with _ | h
    · simp [motzkinPrefixAt, coeff_one]
    · simp [motzkinPrefixAt, coeff_one]
  | succ n ih =>
    intro h
    rcases h with _ | h
    · simp only [motzkinPrefixAt, ↓reduceIte, zero_add, Nat.cast_add]
      rw [ih 0, ih 1, Q_pow_coeff_succ, Q_pow_coeff_succ]
      simp only [show 1 ≤ n + 1 + 0 by omega, show 1 ≤ n + 1 + 0 + 2 by omega,
        show 2 ≤ n + 1 + 0 + 2 by omega, ↓reduceIte]
      rw [show n + 1 + 0 - 1 = n by omega, show n + 1 + 0 + 2 - 1 = n + 2 by omega,
        show n + 1 + 0 + 2 - 2 = n + 1 by omega, show n + 1 + 0 = n + 1 by omega,
        show n + 0 = n by omega]
      by_cases hn : 1 ≤ n
      · simp only [show 2 ≤ n + 1 by omega, ↓reduceIte, show n + 1 - 2 = n - 1 by omega]
        have hsym := Q_pow_symm n (n - 1) (by omega)
        rw [show 2 * n - (n - 1) = n + 1 by omega] at hsym
        linarith
      · have hn0 : n = 0 := by omega
        subst hn0
        simp [coeff_one]
    · simp only [motzkinPrefixAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add]
      rw [ih h, ih (h + 1), ih (h + 2), Q_pow_coeff_succ, Q_pow_coeff_succ]
      simp only [show 1 ≤ n + 1 + (h + 1) by omega, show 2 ≤ n + 1 + (h + 1) by omega,
        show 1 ≤ n + 1 + (h + 1) + 2 by omega, show 2 ≤ n + 1 + (h + 1) + 2 by omega, ↓reduceIte]
      rw [show n + 1 + (h + 1) - 1 = n + h + 1 by omega,
        show n + 1 + (h + 1) - 2 = n + h by omega,
        show n + 1 + (h + 1) + 2 - 1 = n + h + 3 by omega,
        show n + 1 + (h + 1) + 2 - 2 = n + h + 2 by omega,
        show n + 1 + (h + 1) = n + h + 2 by omega,
        show n + (h + 1) = n + h + 1 by omega,
        show n + (h + 2) = n + h + 2 by omega,
        show n + h + 1 + 2 = n + h + 3 by omega]
      ring

private lemma sum_telescope_two (f : ℕ → ℤ) (m : ℕ) :
    ∑ h ∈ Finset.range (m + 1), (f h - f (h + 2)) = f 0 + f 1 - f (m + 1) - f (m + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma bala_companion (n : ℕ) (hn : 1 ≤ n) :
    riordan n = (((a005773 (n + 1) : ℤ) - 2 * trinomialNext n : ℤ) : ℚ) := by
  have ha : (a005773 (n + 1) : ℤ) = trinomialCentral n + trinomialNext n := by
    simp only [a005773, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_sum]
    have hsum : ∑ h ∈ Finset.range (n + 1), (motzkinPrefixAt n h : ℤ) =
        ∑ h ∈ Finset.range (n + 1), ((Q ^ n).coeff (n + h) - (Q ^ n).coeff (n + h + 2)) :=
      Finset.sum_congr rfl fun h _ => motzkinPrefixAt_eq n h
    rw [hsum]
    have htel := sum_telescope_two (fun h => (Q ^ n).coeff (n + h)) n
    have hrew : ∀ h : ℕ, n + (h + 2) = n + h + 2 := fun h => by omega
    simp only [hrew] at htel
    rw [htel, Q_pow_coeff_gt n (n + (n + 1)) (by omega),
      Q_pow_coeff_gt n (n + n + 2) (by omega)]
    have hsym := Q_pow_symm n (n - 1) (by omega)
    rw [show 2 * n - (n - 1) = n + 1 by omega] at hsym
    simp only [add_zero, sub_zero, trinomialCentral, trinomialNext, Q] at hsym ⊢
    linarith
  rw [parent_kurkov n (by omega), ha]
  push_cast
  ring

end A005043C2

theorem OMA.solution : type_of% @OMA.S_oeis_a005043_c2.main :=
  ⟨A005043C2.parent_kurkov, A005043C2.bala_divisibility, A005043C2.bala_companion⟩
