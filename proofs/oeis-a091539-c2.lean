import OMAStatements.S_oeis_a091539_c2
import Mathlib

/-! Proof of oeis-a091539-c2. Part (i) is the proof on upstream main (original author
@treybeathard-jpg, PR #10532), copied with renamed namespaces and its
lemma scaled lifted to a separate theorem. For the other parts, (x^5 D^2)^n
sends x^m to Q_n(m) x^(m+3n) with Q_n(m) the product over i < n of (m+3i)(m+3i-1). The
normal-ordering identity on x^m says Q_n(m) is the sum of S(n,k) m(m-1)...(m-k+1), so the
table is unique (take m = 2, 3) and exists by the Gregory-Newton formula for the polynomial Q_n
of degree 2n. Then S(n,3) = (Q_n(3) - 3 Q_n(2))/6 is 10 times the product formula. -/

namespace A091539C2

open OMA.S_oeis_a091539_c2 Finset Polynomial

theorem scaled (m : ℕ) : 60 * a (m+2) = block (m+2) * numerator (m+2) := by
  have d : 6 ∣ numerator (m+2) := by
    obtain ⟨v, hv⟩ : (2:ℤ) ∣ (m+2).factorial := mod_cast Nat.dvd_factorial two_pos (by omega)
    refine ⟨3^(m+1)*v - 2 * ∏ j ∈ Finset.range m, (3*((j:ℤ)+2)+1), ?_⟩
    simp [numerator, q, Finset.prod_range_succ', hv, pow_succ]
    ring
  have e : 10 ∣ block (m+2) := by simp [block, Finset.prod_range_succ', mul_assoc]
  rw [← Int.mul_ediv_cancel' e, ← Int.mul_ediv_cancel' d]
  simp only [OMA.S_oeis_a091539_c2.a, OMA.S_oeis_a091539_c2.factor,
    OMA.S_oeis_a091539_c2.rescaled]
  ring

theorem part1 : ∀ n : ℕ, 4 ≤ n →
    a n - (3*(n:ℤ)-1)*(6*(n:ℤ)-5)*a (n-1) +
      3*(3*(n:ℤ)-5)*((n:ℤ)-1)*(3*(n:ℤ)-1)*(3*(n:ℤ)-4)*a (n-2) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine mul_left_cancel₀ (by decide : (60:ℤ) ≠ 0) ?_
  simp only [Nat.reduceSubDiff, mul_sub, mul_add, mul_left_comm (60 : ℤ), mul_zero,
    scaled (k+2), scaled (k+1), scaled k]
  simp [numerator, block, q, Finset.prod_range_succ, Nat.factorial_succ]
  ring

noncomputable def Q (n : ℕ) : ℚ[X] :=
  ∏ i ∈ range n, ((X + C (3 * (i:ℚ))) * (X + C (3 * (i:ℚ) - 1)))

theorem natDeg_Q (n : ℕ) : (Q n).natDegree ≤ 2 * n := by
  unfold Q
  refine (natDegree_prod_le _ _).trans ?_
  have h : ∀ i ∈ range n, ((X + C (3 * (i:ℚ))) * (X + C (3 * (i:ℚ) - 1))).natDegree ≤ 2 := by
    intro i _
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_add_C, natDegree_X_add_C]
  refine (sum_le_sum h).trans ?_
  simp [mul_comm]

theorem eval_Q (n : ℕ) (x : ℚ) :
    (Q n).eval x = ∏ i ∈ range n, ((x + 3 * (i:ℚ)) * (x + 3 * (i:ℚ) - 1)) := by
  simp [Q, eval_prod, add_sub_assoc]

theorem xD_mono (c : ℚ) (j : ℕ) :
    xD (C c * X ^ j) = C (c * ((j:ℚ) * ((j:ℚ) - 1))) * X ^ (j + 3) := by
  unfold xD
  rcases j with _ | _ | j
  · simp
  · simp
  · rw [derivative_C_mul_X_pow, derivative_C_mul_X_pow]
    simp only [Nat.add_sub_cancel]
    rw [show j + 2 + 3 = 5 + j by ring, pow_add]
    push_cast
    rw [show (j:ℚ) + 1 + 1 = (j:ℚ) + 2 by ring, show (j:ℚ) + 2 - 1 = (j:ℚ) + 1 by ring]
    simp only [map_mul]
    ring

theorem iter_mono (c : ℚ) (m n : ℕ) :
    xD^[n] (C c * X ^ m) = C (c * (Q n).eval (m:ℚ)) * X ^ (m + 3 * n) := by
  induction n with
  | zero => simp [Q]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, xD_mono]
    congr 1
    · congr 1
      rw [eval_Q, eval_Q, prod_range_succ]
      push_cast
      ring

theorem deriv_iter_add (k : ℕ) (f g : ℚ[X]) :
    derivative^[k] (f + g) = derivative^[k] f + derivative^[k] g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, derivative_add, ih]

theorem xD_add (f g : ℚ[X]) : xD (f + g) = xD f + xD g := by
  simp [xD, mul_add]

theorem iter_add (n : ℕ) (f g : ℚ[X]) : xD^[n] (f + g) = xD^[n] f + xD^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, xD_add, ih]

theorem X_pow_desc (k m : ℕ) :
    (X : ℚ[X]) ^ k * (C ((m.descFactorial k : ℕ) : ℚ) * X ^ (m - k)) =
      C ((m.descFactorial k : ℕ) : ℚ) * X ^ m := by
  by_cases h : k ≤ m
  · rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' h]
  · rw [(Nat.descFactorial_eq_zero_iff_lt).2 (by omega)]
    simp

theorem rhs_mono (S : ℕ → ℕ → ℚ) (n m : ℕ) (c : ℚ) :
    X ^ (3 * n) * ∑ k ∈ Icc 2 (2 * n), C (S n k) * X ^ k * derivative^[k] (C c * X ^ m) =
      C (c * ∑ k ∈ Icc 2 (2 * n), S n k * (m.descFactorial k : ℚ)) * X ^ (m + 3 * n) := by
  have : ∀ k, C (S n k) * X ^ k * derivative^[k] (C c * X ^ m) =
      C (c * (S n k * (m.descFactorial k : ℚ))) * X ^ m := by
    intro k
    rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul]
    rw [show C (S n k) * X ^ k * (C c * (C ((m.descFactorial k : ℕ) : ℚ) * X ^ (m - k))) =
      C (S n k) * C c * (X ^ k * (C ((m.descFactorial k : ℕ) : ℚ) * X ^ (m - k))) by ring,
      X_pow_desc]
    simp only [map_mul]
    ring
  simp_rw [this, ← sum_mul, ← map_sum, ← mul_sum]
  ring

theorem C_mul_X_pow_inj {u v : ℚ} {j : ℕ} (h : C u * (X : ℚ[X]) ^ j = C v * X ^ j) : u = v := by
  have := congrArg (fun p : ℚ[X] => p.coeff j) h
  simpa using this

/-- The normal-ordering identity at one n is equivalent to the interpolation identity. -/
theorem identity_iff (S : ℕ → ℕ → ℚ) (n : ℕ) :
    (∀ f : ℚ[X], xD^[n] f = X ^ (3 * n) *
      ∑ k ∈ Icc 2 (2 * n), C (S n k) * X ^ k * derivative^[k] f) ↔
    (∀ m : ℕ, (Q n).eval (m:ℚ) = ∑ k ∈ Icc 2 (2 * n), S n k * (m.descFactorial k : ℚ)) := by
  constructor
  · intro h m
    have := h (C 1 * X ^ m)
    rw [iter_mono, rhs_mono] at this
    simpa using C_mul_X_pow_inj this
  · intro h f
    induction f using Polynomial.induction_on' with
    | add p r hp hr =>
      rw [iter_add, hp, hr]
      simp only [deriv_iter_add, mul_add, sum_add_distrib]
    | monomial m c =>
      rw [← C_mul_X_pow_eq_monomial, iter_mono, rhs_mono, h m]

noncomputable def Sw (n k : ℕ) : ℚ := (fwdDiff 1)^[k] (Q n).eval 0 / (k.factorial : ℚ)

theorem Sw_big (n k : ℕ) (hk : 2 * n < k) : Sw n k = 0 := by
  have h := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := Q n) (n := k)
    (lt_of_le_of_lt (natDeg_Q n) hk)
  simp [Sw, h]

theorem Q_eval0 (n : ℕ) (hn : 1 ≤ n) : (Q n).eval 0 = 0 := by
  rw [eval_Q]
  exact prod_eq_zero (i := 0) (by simp; omega) (by simp)

theorem Q_eval1 (n : ℕ) (hn : 1 ≤ n) : (Q n).eval 1 = 0 := by
  rw [eval_Q]
  exact prod_eq_zero (i := 0) (by simp; omega) (by simp)

theorem newton (n : ℕ) (hn : 1 ≤ n) (m : ℕ) :
    (Q n).eval (m:ℚ) = ∑ k ∈ Icc 2 (2 * n), Sw n k * (m.descFactorial k : ℚ) := by
  have hN := shift_eq_sum_fwdDiff_iter (1:ℚ) (Q n).eval m 0
  simp only [zero_add, nsmul_eq_mul, mul_one] at hN
  rw [hN]
  set D : ℕ → ℚ := fun k => (fwdDiff 1)^[k] (Q n).eval 0 with hD
  have hT : ∀ k, (m.choose k : ℚ) * D k = Sw n k * (m.descFactorial k : ℚ) := by
    intro k
    rw [Sw, Nat.descFactorial_eq_factorial_mul_choose]
    have : (k.factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    rfl
  have hD0 : D 0 = 0 := by simp [hD, Q_eval0 n hn]
  have hD1 : D 1 = 0 := by simp [hD, fwdDiff, Q_eval0 n hn, Q_eval1 n hn]
  have hDbig : ∀ k, 2 * n < k → D k = 0 := by
    intro k hk
    have h := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := Q n) (n := k)
      (lt_of_le_of_lt (natDeg_Q n) hk)
    simp [hD, h]
  calc ∑ k ∈ range (m + 1), (m.choose k : ℚ) * D k
      = ∑ k ∈ range (m + 2 * n + 1), (m.choose k : ℚ) * D k := by
        apply sum_subset
        · intro k hk; simp at hk ⊢; omega
        · intro k _ hk
          simp at hk
          rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    _ = ∑ k ∈ Icc 2 (2 * n), (m.choose k : ℚ) * D k := by
        symm
        apply sum_subset
        · intro k hk; simp at hk ⊢; omega
        · intro k _ hk
          simp at hk
          rcases Nat.lt_or_ge k 2 with h | h
          · interval_cases k
            · rw [hD0]; simp
            · rw [hD1]; simp
          · rw [hDbig k (by omega)]; simp
    _ = _ := sum_congr rfl fun k _ => hT k

theorem exists_table : ∃ S : ℕ → ℕ → ℚ, IsStirling52 S := by
  refine ⟨Sw, fun n hn => (identity_iff Sw n).2 (newton n hn), fun n k _ hk => Sw_big n k hk⟩

theorem eval_Q3 (n : ℕ) : (Q n).eval 3 = (3:ℚ) ^ n * (n.factorial : ℚ) * (block n : ℚ) := by
  induction n with
  | zero => simp [Q, block]
  | succ n ih =>
    rw [eval_Q] at ih ⊢
    rw [prod_range_succ, ih]
    simp only [block, prod_range_succ, Nat.factorial_succ]
    push_cast
    ring

theorem eval_Q2 (n : ℕ) : (Q n).eval 2 = (block n : ℚ) * (q n : ℚ) := by
  induction n with
  | zero => simp [Q, block, q]
  | succ n ih =>
    rw [eval_Q] at ih ⊢
    rw [prod_range_succ, ih]
    simp only [block, q, prod_range_succ]
    push_cast
    ring

theorem column3 (S : ℕ → ℕ → ℚ) (hS : IsStirling52 S) (n : ℕ) (hn : 1 ≤ n) :
    S n 3 = ((Q n).eval 3 - 3 * (Q n).eval 2) / 6 := by
  have h := (identity_iff S n).1 (hS.1 n hn)
  have h2 := h 2
  have h3 := h 3
  have e2 : ∑ k ∈ Icc 2 (2 * n), S n k * ((Nat.descFactorial 2 k : ℕ) : ℚ) = S n 2 * 2 := by
    rw [sum_eq_single 2]
    · simp [Nat.descFactorial]
    · intro k hk hk2
      simp at hk
      rw [(Nat.descFactorial_eq_zero_iff_lt).2 (by omega)]; simp
    · intro h; simp at h; omega
  have e3 : ∑ k ∈ Icc 2 (2 * n), S n k * ((Nat.descFactorial 3 k : ℕ) : ℚ) =
      S n 2 * 6 + S n 3 * 6 := by
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · obtain rfl : n = 1 := by omega
      rw [hS.2 1 3 le_rfl (by norm_num)]
      simp [Nat.descFactorial]
    · rw [← sum_subset (s₁ := {2, 3})]
      · simp [Nat.descFactorial]
      · intro k hk; simp at hk ⊢; omega
      · intro k hk hk'
        simp at hk hk'
        rw [(Nat.descFactorial_eq_zero_iff_lt).2 (by omega)]; simp
  push_cast at h2 h3
  rw [e2] at h2
  rw [e3] at h3
  rw [h2, h3]
  ring

theorem col_eq_a (S : ℕ → ℕ → ℚ) (hS : IsStirling52 S) (n : ℕ) (hn : 1 ≤ n) :
    S n 3 / 10 = (a n : ℚ) := by
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · obtain rfl : n = 1 := by omega
    rw [hS.2 1 3 le_rfl (by norm_num)]
    have : a 1 = 0 := by decide
    simp [this]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    have hsc := scaled m
    have hq : ((a (m+2) : ℤ) : ℚ) = (block (m+2) : ℚ) * (numerator (m+2) : ℚ) / 60 := by
      have := congrArg (Int.cast : ℤ → ℚ) hsc
      push_cast at this
      linarith
    rw [hq, column3 S hS (m+2) hn, eval_Q3, eval_Q2, numerator]
    push_cast
    ring

theorem part4 (S : ℕ → ℕ → ℚ) (hS : IsStirling52 S) (n : ℕ) (hn : 3 ≤ n) :
    S n 3 / 10 - (3*(n:ℚ)-1)*(6*(n:ℚ)-5)*(S (n-1) 3 / 10) +
      3*(3*(n:ℚ)-5)*((n:ℚ)-1)*(3*(n:ℚ)-1)*(3*(n:ℚ)-4)*(S (n-2) 3 / 10) = 0 := by
  rw [col_eq_a S hS n (by omega), col_eq_a S hS (n-1) (by omega),
    col_eq_a S hS (n-2) (by omega)]
  rcases Nat.lt_or_ge n 4 with h4 | h4
  · obtain rfl : n = 3 := by omega
    have h1 : a 1 = 0 := by decide
    have h2 : a 2 = 1 := by decide
    have h3 : a 3 = 104 := by decide
    simp [h1, h2, h3]
    norm_num
  · have := congrArg (Int.cast : ℤ → ℚ) (part1 n h4)
    push_cast at this
    linarith

end A091539C2

open A091539C2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a091539_c2.main :=
  ⟨part1, exists_table, col_eq_a, part4⟩
