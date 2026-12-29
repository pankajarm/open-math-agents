import OMAStatements.S_oeis_a026377_c2
import Mathlib

open Polynomial

namespace OMA.P_oeis_a026377_c2

open OMA.S_oeis_a026377_c2

/-- The trinomial 1 + 3x + x^2. -/
noncomputable def P : ℤ[X] := X ^ 2 + (3 : ℤ) • X ^ 1 + 1

/-- The coefficient of x^k in (1 + 3x + x^2)^N. -/
noncomputable def cz (N k : ℕ) : ℤ := (P ^ N).coeff k

theorem pow_succ_expand (N : ℕ) :
    P ^ (N + 1) = P ^ N + (3 : ℤ) • (X ^ 1 * P ^ N) + X ^ 2 * P ^ N := by
  rw [pow_succ, P]
  simp only [smul_eq_C_mul]
  ring

/-- Pascal-type rule, for every k. -/
theorem cz_succ (N k : ℕ) :
    cz (N + 1) k = cz N k + 3 * (if 1 ≤ k then cz N (k - 1) else 0)
      + (if 2 ≤ k then cz N (k - 2) else 0) := by
  unfold cz
  rw [pow_succ_expand, coeff_add, coeff_add, coeff_smul, coeff_X_pow_mul', coeff_X_pow_mul']
  simp

theorem hA (N k : ℕ) :
    cz (N + 1) (k + 2) = cz N (k + 2) + 3 * cz N (k + 1) + cz N k := by
  rw [cz_succ]
  simp

theorem cz_zero_left (k : ℕ) : cz 0 k = if k = 0 then 1 else 0 := by
  unfold cz
  rw [pow_zero, coeff_one]

theorem cz_zero_right (N : ℕ) : cz N 0 = 1 := by
  induction N with
  | zero => simp [cz_zero_left]
  | succ N ih => rw [cz_succ]; simp [ih]

theorem cz_big (N : ℕ) : ∀ k : ℕ, 2 * N < k → cz N k = 0 := by
  induction N with
  | zero => intro k hk; rw [cz_zero_left]; simp; omega
  | succ N ih =>
    intro k hk
    rw [cz_succ, ih k (by omega), ih (k - 1) (by omega), ih (k - 2) (by omega)]
    simp

theorem cz_top (N : ℕ) : cz N (2 * N) = 1 := by
  induction N with
  | zero => simp [cz_zero_left]
  | succ N ih =>
    rw [cz_succ, cz_big N (2 * (N + 1)) (by omega), cz_big N (2 * (N + 1) - 1) (by omega)]
    have h : 2 * (N + 1) - 2 = 2 * N := by omega
    rw [h, ih]
    simp

/-- The derivative identity P * (P^N)' = N * P' * P^N. -/
theorem der_id (N : ℕ) :
    P * derivative (P ^ N) = (N : ℤ[X]) * (P ^ N * derivative P) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, derivative_mul]
    push_cast
    linear_combination P * ih

theorem der_P : derivative P = (2 : ℤ) • X ^ 1 + (3 : ℤ) • (1 : ℤ[X]) := by
  rw [P]
  simp only [smul_eq_C_mul, derivative_add, derivative_mul, derivative_C, derivative_X_pow,
    derivative_one]
  simp

theorem der_id' (N : ℕ) :
    derivative (P ^ N) + (3 : ℤ) • (X ^ 1 * derivative (P ^ N)) + X ^ 2 * derivative (P ^ N)
      = (N : ℤ) • ((2 : ℤ) • (X ^ 1 * P ^ N) + (3 : ℤ) • P ^ N) := by
  have h := der_id N
  rw [der_P] at h
  have hP : P = X ^ 2 + C (3 : ℤ) * X ^ 1 + 1 := by rw [P, smul_eq_C_mul]
  have hc : (C (N : ℤ) : ℤ[X]) = (N : ℤ[X]) := by simp
  simp only [smul_eq_C_mul] at h ⊢
  rw [hc]
  linear_combination h - derivative (P ^ N) * hP

theorem hB (N k : ℕ) :
    ((k : ℤ) + 2) * cz N (k + 2) + (3 * ((k : ℤ) + 1) - 3 * N) * cz N (k + 1)
      + ((k : ℤ) - 2 * N) * cz N k = 0 := by
  have h := congrArg (fun p : ℤ[X] => p.coeff (k + 1)) (der_id' N)
  simp only [coeff_add, coeff_smul, coeff_X_pow_mul', coeff_derivative, smul_eq_mul] at h
  unfold cz
  rcases k with _ | j
  · simp at h ⊢
    linear_combination h
  · have e1 : j + 1 + 1 - 1 = j + 1 := by omega
    have e2 : j + 1 + 1 - 2 = j := by omega
    have h1 : 1 ≤ j + 1 + 1 := by omega
    have h2 : 2 ≤ j + 1 + 1 := by omega
    simp only [h1, h2, if_true, e1, e2] at h
    push_cast at h ⊢
    linear_combination h

/-- Even rows of the array are the coefficients of (1 + 3x + x^2)^N. -/
theorem T_even (N : ℕ) : ∀ k : ℕ, (T (2 * N) k : ℤ) = cz N k := by
  induction N with
  | zero =>
    intro k
    rw [cz_zero_left]
    show ((T 0 k : ℕ) : ℤ) = _
    rw [T]
    by_cases h : k = 0 <;> simp [h]
  | succ N ih =>
    -- the odd row in between
    have hodd : ∀ k : ℕ, (T (2 * N + 1) k : ℤ)
        = cz N k + (if 1 ≤ k then cz N (k - 1) else 0) := by
      intro k
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst hN
        show ((T 1 k : ℕ) : ℤ) = _
        rw [T, cz_zero_left]
        rcases k with _ | _ | k
        · simp
        · simp [cz_zero_left]
        · simp [cz_zero_left]
      · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        have e : 2 * (M + 1) + 1 = (2 * M + 1) + 2 := by ring
        rw [e, T]
        by_cases h1 : k = 0 ∨ k = 2 * M + 1 + 2
        · rw [if_pos h1]
          rcases h1 with h1 | h1
          · subst h1; simp [cz_zero_right]
          · subst h1
            have := cz_big (M + 1) (2 * M + 1 + 2) (by omega)
            have ht := cz_top (M + 1)
            have e3 : 2 * M + 1 + 2 - 1 = 2 * (M + 1) := by omega
            simp [this, e3, ht]
        · rw [if_neg h1]
          by_cases h2 : 2 * M + 1 + 2 < k
          · rw [if_pos h2, cz_big (M + 1) k (by omega), cz_big (M + 1) (k - 1) (by omega)]
            simp
          · rw [if_neg h2]
            have h3 : (2 * M + 1) % 2 = 1 := by omega
            rw [if_pos h3]
            have e4 : 2 * M + 1 + 1 = 2 * (M + 1) := by ring
            rw [e4]
            have h5 : 1 ≤ k := by omega
            push_cast
            rw [ih k, ih (k - 1), if_pos h5]
            ring
    intro k
    have e : 2 * (N + 1) = 2 * N + 2 := by ring
    rw [e, T]
    by_cases h1 : k = 0 ∨ k = 2 * N + 2
    · rw [if_pos h1]
      rcases h1 with h1 | h1
      · subst h1; simp [cz_zero_right]
      · subst h1
        have ht := cz_top (N + 1)
        rw [e] at ht
        simp [ht]
    · rw [if_neg h1]
      by_cases h2 : 2 * N + 2 < k
      · rw [if_pos h2, cz_big (N + 1) k (by omega)]
        simp
      · rw [if_neg h2]
        have h3 : ¬ (2 * N) % 2 = 1 := by omega
        rw [if_neg h3]
        push_cast
        rw [hodd k, hodd (k - 1), ih (k - 1), cz_succ]
        have h5 : 1 ≤ k := by omega
        rw [if_pos h5]
        by_cases h6 : 2 ≤ k
        · have h7 : 1 ≤ k - 1 := by omega
          have e8 : k - 1 - 1 = k - 2 := by omega
          rw [if_pos h6, if_pos h7, e8]
          ring
        · have h7 : ¬ 1 ≤ k - 1 := by omega
          rw [if_neg h6, if_neg h7]
          ring

theorem a_eq (m : ℕ) : (a (m + 2) : ℤ) = cz (m + 2) m := by
  unfold a
  rw [T_even]
  simp

theorem main' : ∀ n : ℕ, 4 ≤ n →
    ((n : ℤ) - 2) * (n + 2) * a n - 3 * (n : ℤ) * (2 * n - 1) * a (n - 1)
      + 5 * (n : ℤ) * (n - 1) * a (n - 2) = 0 := by
  intro n hn
  rcases Nat.lt_or_ge n 5 with h | h
  · have h4 : n = 4 := by omega
    subst h4
    have e1 : (4 : ℕ) - 1 = 1 + 2 := rfl
    have e2 : (4 : ℕ) - 2 = 0 + 2 := rfl
    have e0 : (4 : ℕ) = 2 + 2 := rfl
    rw [e1, e2]
    nth_rewrite 4 [e0]
    rw [a_eq, a_eq, a_eq]
    have A1 := hA 2 0
    have A2 := hA 3 0
    have A3 := hA 1 0
    have A4 := cz_succ 2 1
    have A5 := cz_succ 1 1
    have A6 := cz_succ 1 0
    have A7 := cz_succ 0 0
    have A8 := cz_succ 0 1
    have A9 := cz_succ 0 2
    have A10 := cz_succ 3 1
    have A11 := cz_succ 2 0
    have A12 := cz_succ 3 0
    simp [cz_zero_left] at A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12
    push_cast
    simp only [zero_add] at *
    norm_num at *
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have e1 : m + 5 - 1 = (m + 2) + 2 := by omega
    have e2 : m + 5 - 2 = (m + 1) + 2 := by omega
    have e0 : m + 5 = (m + 3) + 2 := by omega
    rw [e1, e2]
    have ha0 : (a (m + 5) : ℤ) = cz (m + 5) (m + 3) := by rw [e0, a_eq]
    rw [ha0, a_eq, a_eq]
    have A1 := hA (m + 3) m
    have A2 := hA (m + 3) (m + 1)
    have A3 := hA (m + 4) (m + 1)
    have B1 := hB (m + 3) m
    have B2 := hB (m + 3) (m + 1)
    have B3 := hB (m + 4) (m + 1)
    push_cast at B1 B2 B3 ⊢
    linear_combination (-3 * ((m : ℤ) + 5) * ((m : ℤ) + 6)) * A1
      + (2 * ((m : ℤ) + 3) * ((m : ℤ) + 5)) * A2
      + (((m : ℤ) + 3) * ((m : ℤ) + 7)) * A3
      + (3 * ((m : ℤ) + 5)) * B1 + (2 * ((m : ℤ) + 5)) * B2 + (-((m : ℤ) + 3)) * B3

end OMA.P_oeis_a026377_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a026377_c2.main := OMA.P_oeis_a026377_c2.main'
