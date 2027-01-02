import OMAStatements.S_mo_103986_c2

/-!
# Proof of `mo-103986-c2`

Credit: @pankajarm.

Proves all four conjuncts of `OMA.S_mo_103986_c2.main`:
- For `n ≤ 1`, `M n d = C n d` for every `d`.
- For `n ≥ 2`, an elementary Chebyshev variance bound gives
  `(n + 1) ^ d ≤ 18 * n * √d * M n d`, while a supporting-line factorial inequality combined with
  Stirling's bounds gives `C n d * (√d) ^ n ≤ A_n * (n + 1) ^ d` for `d ≥ n + 1`.
- Combining the two yields `c * d ^ ((n - 1) / 2) * C n d ≤ M n d` for all `d` (for a constant
  `c > 0` depending only on `n`), which immediately implies `M n d / C n d → ∞`, the absence of
  any `d`-independent constant `K` bounding `M n d / C n d`, and in particular the failure of the
  proposed constant `binom(n + 1, ⌊(n + 1) / 2⌋)`.
-/

open OMA.S_mo_103986_c2

private noncomputable def P (n : ℕ) : Polynomial ℕ :=
  ∑ i ∈ Finset.range (n + 1), (Polynomial.X : Polynomial ℕ) ^ i

private theorem coeff_P_pow_succ (n d m : ℕ) :
    ((P n) ^ (d + 1)).coeff m =
      ∑ i ∈ Finset.range (n + 1), if i ≤ m then ((P n) ^ d).coeff (m - i) else 0 := by
  rw [pow_succ', P, Finset.sum_mul, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun i _ => Polynomial.coeff_X_pow_mul' _ i m

private theorem coeff_P_pow_eq_zero_of_gt (n d m : ℕ) (hm : n * d < m) :
    ((P n) ^ d).coeff m = 0 := by
  induction d generalizing m with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    simp [show m ≠ 0 by omega]
  | succ d ih =>
    rw [coeff_P_pow_succ]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    split_ifs with him
    · have hnd : n * (d + 1) = n * d + n := by ring
      exact ih (m - i) (by omega)
    · rfl

private theorem sum_f_mul_coeff_succ (n d : ℕ) (f : ℕ → ℤ) :
    ∑ m ∈ Finset.range (n * (d + 1) + 1), f m * (((P n) ^ (d + 1)).coeff m : ℤ) =
      ∑ k ∈ Finset.range (n * d + 1), ∑ i ∈ Finset.range (n + 1),
        f (k + i) * (((P n) ^ d).coeff k : ℤ) := by
  have h1 : ∀ m, f m * (((P n) ^ (d + 1)).coeff m : ℤ) =
      ∑ i ∈ Finset.range (n + 1),
        if i ≤ m then f m * (((P n) ^ d).coeff (m - i) : ℤ) else 0 := by
    intro m
    rw [coeff_P_pow_succ, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm (s := Finset.range (n * (d + 1) + 1)),
    Finset.sum_comm (s := Finset.range (n * d + 1))]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : Finset.Ico i (n * d + 1 + i) ⊆ Finset.range (n * (d + 1) + 1) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    rw [Finset.mem_range]
    have hnd : n * (d + 1) = n * d + n := by ring
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_Ico_eq_sum_range]
    have hlen : n * d + 1 + i - i = n * d + 1 := by omega
    rw [hlen]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hik : i ≤ i + k := Nat.le_add_right i k
    simp [hik, Nat.add_comm]
  · intro m hm hnot
    rw [Finset.mem_Ico] at hnot
    split_ifs with him
    · have hgt : n * d < m - i := by omega
      rw [coeff_P_pow_eq_zero_of_gt n d (m - i) hgt]
      simp
    · rfl

private theorem sum_coeff_P_pow (n d : ℕ) :
    ∑ k ∈ Finset.range (n * d + 1), (((P n) ^ d).coeff k : ℤ) = ((n : ℤ) + 1) ^ d := by
  induction d with
  | zero =>
    simp [P, Polynomial.coeff_one]
  | succ d ih =>
    have h := sum_f_mul_coeff_succ n d (fun _ => 1)
    simp only [one_mul] at h
    rw [h]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.mul_sum, ih]
    push_cast
    ring

private theorem sum_two_mul_sub (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (2 * (i : ℤ) - (n : ℤ)) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hshift :
        ∑ i ∈ Finset.range (n + 1), (2 * (i : ℤ) - ((n + 1 : ℕ) : ℤ)) =
          (∑ i ∈ Finset.range (n + 1), (2 * (i : ℤ) - (n : ℤ))) - ((n + 1 : ℕ) : ℤ) := by
      have hsub :
          ∑ i ∈ Finset.range (n + 1), (2 * (i : ℤ) - ((n + 1 : ℕ) : ℤ)) =
            ∑ i ∈ Finset.range (n + 1), ((2 * (i : ℤ) - (n : ℤ)) - 1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring
      rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
      simp
    rw [hshift, ih]
    push_cast
    ring

private theorem sum_two_mul_sub_sq_le (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (2 * (i : ℤ) - (n : ℤ)) ^ 2 ≤
      ((n : ℤ) + 1) * (n : ℤ) ^ 2 := by
  calc
    ∑ i ∈ Finset.range (n + 1), (2 * (i : ℤ) - (n : ℤ)) ^ 2
        ≤ ∑ _i ∈ Finset.range (n + 1), (n : ℤ) ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hin : (i : ℤ) ≤ (n : ℤ) := by
            exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h0 : (0 : ℤ) ≤ (i : ℤ) := Nat.cast_nonneg i
          nlinarith
    _ = ((n : ℤ) + 1) * (n : ℤ) ^ 2 := by
          simp [Finset.sum_const, Finset.card_range]

private theorem varSum_le (n d : ℕ) :
    ∑ k ∈ Finset.range (n * d + 1),
        (2 * (k : ℤ) - (n : ℤ) * (d : ℤ)) ^ 2 * (((P n) ^ d).coeff k : ℤ) ≤
      (d : ℤ) * (n : ℤ) ^ 2 * ((n : ℤ) + 1) ^ d := by
  induction d with
  | zero =>
    simp [P, Polynomial.coeff_one]
  | succ d ih =>
    have hconv := sum_f_mul_coeff_succ n d (fun m => (2 * (m : ℤ) - (n : ℤ) * ((d + 1 : ℕ) : ℤ)) ^ 2)
    rw [hconv]
    have hinner : ∀ k ∈ Finset.range (n * d + 1),
        ∑ i ∈ Finset.range (n + 1),
            (2 * ((k + i : ℕ) : ℤ) - (n : ℤ) * ((d + 1 : ℕ) : ℤ)) ^ 2 *
              (((P n) ^ d).coeff k : ℤ) ≤
          (((n : ℤ) + 1) * (2 * (k : ℤ) - (n : ℤ) * (d : ℤ)) ^ 2 +
            ((n : ℤ) + 1) * (n : ℤ) ^ 2) * (((P n) ^ d).coeff k : ℤ) := by
      intro k _
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hexp :
          ∑ i ∈ Finset.range (n + 1),
              (2 * ((k + i : ℕ) : ℤ) - (n : ℤ) * ((d + 1 : ℕ) : ℤ)) ^ 2 =
            ∑ i ∈ Finset.range (n + 1),
              ((2 * (k : ℤ) - (n : ℤ) * (d : ℤ)) ^ 2 +
                2 * (2 * (k : ℤ) - (n : ℤ) * (d : ℤ)) * (2 * (i : ℤ) - (n : ℤ)) +
                (2 * (i : ℤ) - (n : ℤ)) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring
      rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, sum_two_mul_sub, mul_zero, add_zero]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      linarith [sum_two_mul_sub_sq_le n]
    calc
      ∑ k ∈ Finset.range (n * d + 1), ∑ i ∈ Finset.range (n + 1),
            (2 * ((k + i : ℕ) : ℤ) - (n : ℤ) * ((d + 1 : ℕ) : ℤ)) ^ 2 *
              (((P n) ^ d).coeff k : ℤ)
          ≤ ∑ k ∈ Finset.range (n * d + 1),
              (((n : ℤ) + 1) * (2 * (k : ℤ) - (n : ℤ) * (d : ℤ)) ^ 2 +
                ((n : ℤ) + 1) * (n : ℤ) ^ 2) * (((P n) ^ d).coeff k : ℤ) :=
            Finset.sum_le_sum hinner
      _ = ((n : ℤ) + 1) *
            (∑ k ∈ Finset.range (n * d + 1),
              (2 * (k : ℤ) - (n : ℤ) * (d : ℤ)) ^ 2 * (((P n) ^ d).coeff k : ℤ)) +
          ((n : ℤ) + 1) * (n : ℤ) ^ 2 *
            (∑ k ∈ Finset.range (n * d + 1), (((P n) ^ d).coeff k : ℤ)) := by
            have hsplit :
                ∑ k ∈ Finset.range (n * d + 1),
                    (((n : ℤ) + 1) * (2 * (k : ℤ) - (n : ℤ) * (d : ℤ)) ^ 2 +
                      ((n : ℤ) + 1) * (n : ℤ) ^ 2) * (((P n) ^ d).coeff k : ℤ) =
                  (∑ k ∈ Finset.range (n * d + 1),
                    ((n : ℤ) + 1) *
                      ((2 * (k : ℤ) - (n : ℤ) * (d : ℤ)) ^ 2 * (((P n) ^ d).coeff k : ℤ))) +
                  (∑ k ∈ Finset.range (n * d + 1),
                    (((n : ℤ) + 1) * (n : ℤ) ^ 2) * (((P n) ^ d).coeff k : ℤ)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              ring
            rw [hsplit, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ((n : ℤ) + 1) * ((d : ℤ) * (n : ℤ) ^ 2 * ((n : ℤ) + 1) ^ d) +
          ((n : ℤ) + 1) * (n : ℤ) ^ 2 * ((n : ℤ) + 1) ^ d := by
            rw [sum_coeff_P_pow]
            have hpos : (0 : ℤ) ≤ (n : ℤ) + 1 := by positivity
            linarith [mul_le_mul_of_nonneg_left ih hpos]
      _ = ((d + 1 : ℕ) : ℤ) * (n : ℤ) ^ 2 * ((n : ℤ) + 1) ^ (d + 1) := by
            push_cast
            ring

private theorem chebyshev_M_lower (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ((n + 1 : ℝ) ^ d) ≤ 18 * (n : ℝ) * Real.sqrt (d : ℝ) * (M n d : ℝ) := by
  set R : ℕ := 2 * n * (Nat.sqrt d + 1)
  have hR_sq : 2 * (d : ℤ) * (n : ℤ) ^ 2 ≤ (R : ℤ) ^ 2 := by
    have hsqrt : d < (Nat.sqrt d + 1) ^ 2 := by
      rw [sq]
      exact Nat.lt_succ_sqrt d
    have hsqrtZ : (d : ℤ) ≤ ((Nat.sqrt d + 1 : ℕ) : ℤ) ^ 2 := by
      exact_mod_cast le_of_lt hsqrt
    have hnZ : (0 : ℤ) ≤ (n : ℤ) ^ 2 := sq_nonneg _
    have hRcast : (R : ℤ) = 2 * (n : ℤ) * ((Nat.sqrt d + 1 : ℕ) : ℤ) := by
      simp [R]
    rw [hRcast]
    nlinarith
  set S := (Finset.range (n * d + 1)).filter
    (fun k : ℕ => |2 * (k : ℤ) - (n : ℤ) * (d : ℤ)| ≤ (R : ℤ))
  set T := (Finset.range (n * d + 1)).filter
    (fun k : ℕ => ¬ |2 * (k : ℤ) - (n : ℤ) * (d : ℤ)| ≤ (R : ℤ))
  have hST :
      (∑ k ∈ S, (((P n) ^ d).coeff k : ℤ)) + (∑ k ∈ T, (((P n) ^ d).coeff k : ℤ)) =
        ((n : ℤ) + 1) ^ d := by
    rw [Finset.sum_filter_add_sum_filter_not, sum_coeff_P_pow]
  have hT_bound :
      2 * (d : ℤ) * (n : ℤ) ^ 2 * (∑ k ∈ T, (((P n) ^ d).coeff k : ℤ)) ≤
        (d : ℤ) * (n : ℤ) ^ 2 * ((n : ℤ) + 1) ^ d := by
    calc
      2 * (d : ℤ) * (n : ℤ) ^ 2 * (∑ k ∈ T, (((P n) ^ d).coeff k : ℤ))
          = ∑ k ∈ T, 2 * (d : ℤ) * (n : ℤ) ^ 2 * (((P n) ^ d).coeff k : ℤ) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ T, (2 * (k : ℤ) - (n : ℤ) * (d : ℤ)) ^ 2 * (((P n) ^ d).coeff k : ℤ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hnot : (R : ℤ) < |2 * (k : ℤ) - (n : ℤ) * (d : ℤ)| := by
              have := (Finset.mem_filter.mp hk).2
              linarith
            have hsq : (R : ℤ) ^ 2 ≤ (2 * (k : ℤ) - (n : ℤ) * (d : ℤ)) ^ 2 := by
              have hR0 : (0 : ℤ) ≤ (R : ℤ) := Nat.cast_nonneg R
              have h1 : (R : ℤ) ^ 2 ≤ |2 * (k : ℤ) - (n : ℤ) * (d : ℤ)| ^ 2 :=
                sq_le_sq' (by linarith) (le_of_lt hnot)
              simpa [sq_abs] using h1
            exact mul_le_mul_of_nonneg_right (hR_sq.trans hsq) (Nat.cast_nonneg _)
      _ ≤ ∑ k ∈ Finset.range (n * d + 1),
            (2 * (k : ℤ) - (n : ℤ) * (d : ℤ)) ^ 2 * (((P n) ^ d).coeff k : ℤ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro k _ _
            positivity
      _ ≤ (d : ℤ) * (n : ℤ) ^ 2 * ((n : ℤ) + 1) ^ d := varSum_le n d
  have hdn_pos : (0 : ℤ) < (d : ℤ) * (n : ℤ) ^ 2 := by
    have hd0 : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
    have hn0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
    positivity
  have hT_half : 2 * (∑ k ∈ T, (((P n) ^ d).coeff k : ℤ)) ≤ ((n : ℤ) + 1) ^ d := by
    nlinarith
  have hS_half : ((n : ℤ) + 1) ^ d ≤ 2 * (∑ k ∈ S, (((P n) ^ d).coeff k : ℤ)) := by
    linarith
  have hS_le : ∑ k ∈ S, (((P n) ^ d).coeff k : ℤ) ≤ (S.card : ℤ) * (M n d : ℤ) := by
    calc
      ∑ k ∈ S, (((P n) ^ d).coeff k : ℤ)
          ≤ ∑ _k ∈ S, (M n d : ℤ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            exact_mod_cast Finset.le_sup
              (f := fun j => ((P n) ^ d).coeff j) (Finset.mem_filter.mp hk).1
      _ = (S.card : ℤ) * (M n d : ℤ) := by simp [Finset.sum_const]
  have hScard : S.card ≤ 2 * R + 1 := by
    have hcard : S.card ≤
        (Finset.Icc ((n : ℤ) * (d : ℤ) - (R : ℤ)) ((n : ℤ) * (d : ℤ) + (R : ℤ))).card := by
      refine Finset.card_le_card_of_injOn (fun k : ℕ => 2 * (k : ℤ)) ?_ ?_
      · intro k hk
        have habs := (Finset.mem_filter.mp hk).2
        rw [abs_le] at habs
        rw [Finset.mem_coe, Finset.mem_Icc]
        constructor <;> linarith
      · intro k₁ _ k₂ _ h
        have : (k₁ : ℤ) = (k₂ : ℤ) := by linarith
        exact_mod_cast this
    have hIcc :
        (Finset.Icc ((n : ℤ) * (d : ℤ) - (R : ℤ)) ((n : ℤ) * (d : ℤ) + (R : ℤ))).card =
          2 * R + 1 := by
      rw [Int.card_Icc]
      omega
    omega
  have hZ : ((n : ℤ) + 1) ^ d ≤ 2 * ((2 * R + 1 : ℕ) : ℤ) * (M n d : ℤ) := by
    have hScardZ : (S.card : ℤ) ≤ ((2 * R + 1 : ℕ) : ℤ) := by exact_mod_cast hScard
    have hM0 : (0 : ℤ) ≤ (M n d : ℤ) := Nat.cast_nonneg _
    nlinarith
  have hR_real : ((n + 1 : ℝ) ^ d) ≤ 2 * ((2 * R + 1 : ℕ) : ℝ) * (M n d : ℝ) := by
    exact_mod_cast hZ
  have hsqrt_le : (Nat.sqrt d : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le d
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2R1 : ((2 * R + 1 : ℕ) : ℝ) ≤ 9 * (n : ℝ) * Real.sqrt (d : ℝ) := by
    have hRdef : ((2 * R + 1 : ℕ) : ℝ) = 4 * (n : ℝ) * ((Nat.sqrt d : ℝ) + 1) + 1 := by
      simp [R]
      ring
    rw [hRdef]
    nlinarith
  have hM0 : (0 : ℝ) ≤ (M n d : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem factorial_mul_pow_le_add (q t : ℕ) :
    q.factorial * (q + 1) ^ t ≤ (q + t).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, Nat.factorial_succ, mul_comm (q + t + 1)]
    exact Nat.mul_le_mul ih (by omega)

private theorem factorial_add_le_mul_pow (a t : ℕ) :
    (a + t).factorial ≤ a.factorial * (a + t + 1) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, mul_comm (a + t + 1)]
    calc
      (a + t).factorial * (a + t + 1)
          ≤ (a.factorial * (a + t + 1) ^ t) * (a + t + 1) :=
            Nat.mul_le_mul_right _ ih
      _ ≤ (a.factorial * (a + t + 1 + 1) ^ t) * (a + t + 1 + 1) := by
            refine Nat.mul_le_mul ?_ (by omega)
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) t)
      _ = a.factorial * (a + t + 1 + 1) ^ (t + 1) := by
            rw [mul_assoc, ← pow_succ]

private theorem factorial_supporting_line (m q : ℕ) :
    q.factorial * (q + 1) ^ m ≤ m.factorial * (q + 1) ^ q := by
  rcases le_total q m with hqm | hmq
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hqm
    calc
      q.factorial * (q + 1) ^ (q + t)
          = (q.factorial * (q + 1) ^ t) * (q + 1) ^ q := by
            rw [pow_add]; ring
      _ ≤ (q + t).factorial * (q + 1) ^ q :=
            Nat.mul_le_mul_right _ (factorial_mul_pow_le_add q t)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmq
    calc
      (m + t).factorial * (m + t + 1) ^ m
          ≤ (m.factorial * (m + t + 1) ^ t) * (m + t + 1) ^ m :=
            Nat.mul_le_mul_right _ (factorial_add_le_mul_pow m t)
      _ = m.factorial * (m + t + 1) ^ (m + t) := by
            rw [pow_add]; ring

private theorem factorial_div_rem_le (n q r : ℕ) (hr : r ≤ n + 1) :
    ((n + 1) * q + r).factorial ≤ ((n + 1) * q).factorial * ((n + 1) * (q + 1)) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, mul_comm ((n + 1) * q + r + 1), pow_succ, ← mul_assoc]
    refine Nat.mul_le_mul (ih (by omega)) ?_
    nlinarith

private theorem C_mul_q_fact_le (n d : ℕ) :
    C n d * (d / (n + 1)).factorial ^ (n + 1) ≤
      ((n + 1) * (d / (n + 1))).factorial * (n + 1) ^ (d % (n + 1)) := by
  set q := d / (n + 1)
  set r := d % (n + 1)
  have hdr : (n + 1) * q + r = d := Nat.div_add_mod d (n + 1)
  have hrle : r ≤ n + 1 := le_of_lt (Nat.mod_lt d (Nat.succ_pos n))
  unfold C
  have hsup : ∀ k ∈ Finset.Nat.antidiagonalTuple (n + 1) d,
      Nat.multinomial Finset.univ k * q.factorial ^ (n + 1) ≤
        ((n + 1) * q).factorial * (n + 1) ^ r := by
    intro k hk
    have hsum : ∑ i : Fin (n + 1), k i = d := Finset.Nat.mem_antidiagonalTuple.mp hk
    have hprod_supp :
        q.factorial ^ (n + 1) * (q + 1) ^ d ≤
          (∏ i : Fin (n + 1), (k i).factorial) * (q + 1) ^ ((n + 1) * q) := by
      have h1 :
          ∏ i : Fin (n + 1), (q.factorial * (q + 1) ^ k i) ≤
            ∏ i : Fin (n + 1), ((k i).factorial * (q + 1) ^ q) :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => factorial_supporting_line (k i) q)
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.prod_pow_eq_pow_sum, Finset.card_univ, Fintype.card_fin, hsum, ← pow_mul,
        mul_comm q (n + 1)] at h1
      exact h1
    have hdenom : q.factorial ^ (n + 1) * (q + 1) ^ r ≤ ∏ i : Fin (n + 1), (k i).factorial := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (Nat.succ_pos q) (n := (n + 1) * q))
      calc
        (q.factorial ^ (n + 1) * (q + 1) ^ r) * (q + 1) ^ ((n + 1) * q)
            = q.factorial ^ (n + 1) * (q + 1) ^ d := by
              rw [mul_assoc, ← pow_add, add_comm r, hdr]
        _ ≤ (∏ i : Fin (n + 1), (k i).factorial) * (q + 1) ^ ((n + 1) * q) := hprod_supp
    have hspec : (∏ i : Fin (n + 1), (k i).factorial) * Nat.multinomial Finset.univ k = d.factorial := by
      rw [Nat.multinomial_spec, hsum]
    have hstep : d.factorial ≤ ((n + 1) * q).factorial * (n + 1) ^ r * (q + 1) ^ r := by
      rw [← hdr, mul_assoc, ← mul_pow]
      exact factorial_div_rem_le n q r hrle
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (Nat.succ_pos q) (n := r))
    calc
      (Nat.multinomial Finset.univ k * q.factorial ^ (n + 1)) * (q + 1) ^ r
          = Nat.multinomial Finset.univ k * (q.factorial ^ (n + 1) * (q + 1) ^ r) := by ring
      _ ≤ Nat.multinomial Finset.univ k * (∏ i : Fin (n + 1), (k i).factorial) :=
            Nat.mul_le_mul_left _ hdenom
      _ = d.factorial := by rw [mul_comm, hspec]
      _ ≤ (((n + 1) * q).factorial * (n + 1) ^ r) * (q + 1) ^ r := hstep
  have hle :
      (Finset.Nat.antidiagonalTuple (n + 1) d).sup (fun k => Nat.multinomial Finset.univ k) *
          q.factorial ^ (n + 1) ≤
        ((n + 1) * q).factorial * (n + 1) ^ r := by
    have hsup' :
        (Finset.Nat.antidiagonalTuple (n + 1) d).sup (fun k => Nat.multinomial Finset.univ k) ≤
          (((n + 1) * q).factorial * (n + 1) ^ r) / q.factorial ^ (n + 1) := by
      refine Finset.sup_le fun k hk => ?_
      exact (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.factorial_pos q))).2 (hsup k hk)
    calc
      (Finset.Nat.antidiagonalTuple (n + 1) d).sup (fun k => Nat.multinomial Finset.univ k) *
            q.factorial ^ (n + 1)
          ≤ ((((n + 1) * q).factorial * (n + 1) ^ r) / q.factorial ^ (n + 1)) *
              q.factorial ^ (n + 1) := Nat.mul_le_mul_right _ hsup'
      _ ≤ ((n + 1) * q).factorial * (n + 1) ^ r := Nat.div_mul_le_self _ _
  exact hle

private theorem factorial_le_stirling_upper (m : ℕ) (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
  have hm_eq : m = (m - 1) + 1 := by omega
  have hant : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq 1 := by
    rw [hm_eq]
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le (m - 1))
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one] at hant
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hden : 0 < Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by positivity
  have hmul : (m.factorial : ℝ) ≤
      (Real.exp 1 / Real.sqrt 2) * (Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) :=
    (div_le_iff₀ hden).mp hant
  have hsqrt2 : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt (m : ℝ) :=
    Real.sqrt_mul (by norm_num) (m : ℝ)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  rw [hsqrt2] at hmul
  have hsimp :
      (Real.exp 1 / Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) =
        Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
    field_simp [hne]
  linarith

private theorem sqrt_mul_pow_le_factorial (q : ℕ) :
    Real.sqrt (q : ℝ) * ((q : ℝ) / Real.exp 1) ^ q ≤ (q.factorial : ℝ) := by
  have h := Stirling.le_factorial_stirling q
  have hpi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have hsqrt : Real.sqrt (2 * Real.pi * (q : ℝ)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt (q : ℝ) :=
    Real.sqrt_mul (by positivity) (q : ℝ)
  rw [hsqrt] at h
  have h1 : Real.sqrt (q : ℝ) ≤ Real.sqrt (2 * Real.pi) * Real.sqrt (q : ℝ) := by
    nlinarith [Real.sqrt_nonneg (q : ℝ)]
  have hpow : (0 : ℝ) ≤ ((q : ℝ) / Real.exp 1) ^ q := by positivity
  exact (mul_le_mul_of_nonneg_right h1 hpow).trans h

private theorem C_stirling_upper (n d : ℕ) (hd : n + 1 ≤ d) :
    (C n d : ℝ) * (Real.sqrt (d : ℝ)) ^ n ≤
      Real.exp 1 * Real.sqrt ((n + 1 : ℕ) : ℝ) * (Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))) ^ n *
        ((n + 1 : ℝ) ^ d) := by
  set q := d / (n + 1)
  set r := d % (n + 1)
  have hq1 : 1 ≤ q := Nat.div_pos hd (Nat.succ_pos n)
  have hdr : (n + 1) * q + r = d := Nat.div_add_mod d (n + 1)
  have hrlt : r < n + 1 := Nat.mod_lt d (Nat.succ_pos n)
  have hmainN : (C n d : ℝ) * (q.factorial : ℝ) ^ (n + 1) ≤
      (((n + 1) * q).factorial : ℝ) * ((n + 1 : ℝ) ^ r) := by
    exact_mod_cast C_mul_q_fact_le n d
  have hlow : (Real.sqrt (q : ℝ)) ^ (n + 1) * ((q : ℝ) / Real.exp 1) ^ ((n + 1) * q) ≤
      (q.factorial : ℝ) ^ (n + 1) := by
    have h1 := pow_le_pow_left₀ (by positivity) (sqrt_mul_pow_le_factorial q) (n + 1)
    rw [mul_pow, ← pow_mul, mul_comm q (n + 1)] at h1
    exact h1
  have hup : (((n + 1) * q).factorial : ℝ) ≤
      Real.exp 1 * Real.sqrt (((n + 1) * q : ℕ) : ℝ) *
        ((((n + 1) * q : ℕ) : ℝ) / Real.exp 1) ^ ((n + 1) * q) :=
    factorial_le_stirling_upper ((n + 1) * q) (by nlinarith)
  have hcomb :
      (C n d : ℝ) * ((Real.sqrt (q : ℝ)) ^ (n + 1) * ((q : ℝ) / Real.exp 1) ^ ((n + 1) * q)) ≤
        (Real.exp 1 * Real.sqrt (((n + 1) * q : ℕ) : ℝ) *
          ((((n + 1) * q : ℕ) : ℝ) / Real.exp 1) ^ ((n + 1) * q)) * ((n + 1 : ℝ) ^ r) := by
    calc
      (C n d : ℝ) * ((Real.sqrt (q : ℝ)) ^ (n + 1) * ((q : ℝ) / Real.exp 1) ^ ((n + 1) * q))
          ≤ (C n d : ℝ) * (q.factorial : ℝ) ^ (n + 1) :=
            mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg _)
      _ ≤ (((n + 1) * q).factorial : ℝ) * ((n + 1 : ℝ) ^ r) := hmainN
      _ ≤ _ := mul_le_mul_of_nonneg_right hup (by positivity)
  have hpow_split :
      ((((n + 1) * q : ℕ) : ℝ) / Real.exp 1) ^ ((n + 1) * q) =
        ((n + 1 : ℝ) ^ ((n + 1) * q)) * ((q : ℝ) / Real.exp 1) ^ ((n + 1) * q) := by
    rw [Nat.cast_mul, mul_div_assoc, mul_pow]
    norm_cast
  have hsqrt_split :
      Real.sqrt (((n + 1) * q : ℕ) : ℝ) = Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt (q : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  rw [hpow_split, hsqrt_split] at hcomb
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hfac_pos : 0 < Real.sqrt (q : ℝ) * ((q : ℝ) / Real.exp 1) ^ ((n + 1) * q) := by positivity
  have hC_q :
      (C n d : ℝ) * (Real.sqrt (q : ℝ)) ^ n ≤
        Real.exp 1 * Real.sqrt ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℝ) ^ d) := by
    have hpow_d : ((n + 1 : ℝ) ^ ((n + 1) * q)) * ((n + 1 : ℝ) ^ r) = (n + 1 : ℝ) ^ d := by
      rw [← pow_add, hdr]
    refine le_of_mul_le_mul_right ?_ hfac_pos
    have hL :
        (C n d : ℝ) * (Real.sqrt (q : ℝ)) ^ n *
            (Real.sqrt (q : ℝ) * ((q : ℝ) / Real.exp 1) ^ ((n + 1) * q)) =
          (C n d : ℝ) * ((Real.sqrt (q : ℝ)) ^ (n + 1) * ((q : ℝ) / Real.exp 1) ^ ((n + 1) * q)) := by
      rw [pow_succ]; ring
    have hR :
        Real.exp 1 * Real.sqrt ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℝ) ^ d) *
            (Real.sqrt (q : ℝ) * ((q : ℝ) / Real.exp 1) ^ ((n + 1) * q)) =
          (Real.exp 1 * (Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt (q : ℝ)) *
            ((n + 1 : ℝ) ^ ((n + 1) * q) * ((q : ℝ) / Real.exp 1) ^ ((n + 1) * q))) *
            ((n + 1 : ℝ) ^ r) := by
      rw [← hpow_d]; ring
    rw [hL, hR]
    exact hcomb
  have hd_le_q : (d : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) * (q : ℝ) := by
    have : d ≤ 2 * (n + 1) * q := by nlinarith
    exact_mod_cast this
  have hsqrt_d :
      Real.sqrt (d : ℝ) ≤ Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) * Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hd_le_q
  have hpow_d :
      (Real.sqrt (d : ℝ)) ^ n ≤
        (Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))) ^ n * (Real.sqrt (q : ℝ)) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_d n
  calc
    (C n d : ℝ) * (Real.sqrt (d : ℝ)) ^ n
        ≤ (C n d : ℝ) * ((Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))) ^ n * (Real.sqrt (q : ℝ)) ^ n) :=
          mul_le_mul_of_nonneg_left hpow_d (Nat.cast_nonneg _)
    _ = (Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))) ^ n * ((C n d : ℝ) * (Real.sqrt (q : ℝ)) ^ n) := by
          ring
    _ ≤ (Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))) ^ n *
          (Real.exp 1 * Real.sqrt ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℝ) ^ d)) :=
          mul_le_mul_of_nonneg_left hC_q (by positivity)
    _ = Real.exp 1 * Real.sqrt ((n + 1 : ℕ) : ℝ) * (Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))) ^ n *
          ((n + 1 : ℝ) ^ d) := by ring

private theorem one_le_M (n d : ℕ) : 1 ≤ M n d := by
  have h0 : ((P n) ^ d).coeff 0 = 1 := by
    induction d with
    | zero => simp [P, Polynomial.coeff_one]
    | succ d ih =>
      rw [coeff_P_pow_succ]
      rw [Finset.sum_eq_single 0]
      · simp [ih]
      · intro i _ hi0
        have : ¬ i ≤ 0 := by omega
        simp [this]
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
  rw [← h0]
  exact Finset.le_sup (f := fun k => ((P n) ^ d).coeff k)
    (Finset.mem_range.mpr (Nat.succ_pos _))

private theorem one_le_C (n d : ℕ) : 1 ≤ C n d := by
  let k₀ : Fin (n + 1) → ℕ := fun i => if i = 0 then d else 0
  have hk₀ : k₀ ∈ Finset.Nat.antidiagonalTuple (n + 1) d := by
    rw [Finset.Nat.mem_antidiagonalTuple]
    simp [k₀]
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin (n + 1))) k₀
  have hsum : ∑ i : Fin (n + 1), k₀ i = d := Finset.Nat.mem_antidiagonalTuple.mp hk₀
  rw [hsum] at hspec
  have hpos : 0 < Nat.multinomial Finset.univ k₀ := by
    by_contra h
    have h0 : Nat.multinomial Finset.univ k₀ = 0 := by omega
    rw [h0, mul_zero] at hspec
    exact (Nat.factorial_pos d).ne hspec
  exact Nat.succ_le_of_lt (lt_of_lt_of_le hpos
    (Finset.le_sup (f := fun k => Nat.multinomial Finset.univ k) hk₀))

private theorem C_le_factorial (n d : ℕ) : C n d ≤ d.factorial := by
  unfold C
  refine Finset.sup_le fun k hk => ?_
  have hsum : ∑ i : Fin (n + 1), k i = d := Finset.Nat.mem_antidiagonalTuple.mp hk
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin (n + 1))) k
  rw [hsum] at hspec
  have hprod : 1 ≤ ∏ i : Fin (n + 1), (k i).factorial :=
    Finset.one_le_prod' fun i _ => Nat.factorial_pos (k i)
  nlinarith

private theorem sqrt_pow_sub_one (n d : ℕ) (hn : 2 ≤ n) :
    (Real.sqrt (d : ℝ)) ^ (n - 1) = (d : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  ring

/-- Part (iv) and its corollaries (iii) and (i): power-law lower bound for `n ≥ 2`. -/
private theorem growth_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ,
      c * (d : ℝ) ^ (((n : ℝ) - 1) / 2) * (C n d : ℝ) ≤ (M n d : ℝ) := by
  set A : ℝ :=
    18 * (n : ℝ) * Real.exp 1 * Real.sqrt ((n + 1 : ℕ) : ℝ) *
      (Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))) ^ n
  have hApos : 0 < A := by
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    positivity
  set B : ℝ := ((n : ℝ) ^ n) * ((n.factorial : ℕ) : ℝ)
  have hBpos : 0 < B := by
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hf : (0 : ℝ) < ((n.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos n
    positivity
  refine ⟨min (1 / A) (1 / B), lt_min (by positivity) (by positivity), fun d => ?_⟩
  by_cases hd0 : d = 0
  · subst hd0
    have hexp_ne : (((n : ℝ) - 1) / 2) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [Nat.cast_zero, Real.zero_rpow hexp_ne, mul_zero, zero_mul]
    exact Nat.cast_nonneg _
  · by_cases hdn : n + 1 ≤ d
    · have hd1 : 1 ≤ d := by omega
      have hC := C_stirling_upper n d hdn
      have hM := chebyshev_M_lower n d (by omega) hd1
      have hcomb :
          (C n d : ℝ) * (Real.sqrt (d : ℝ)) ^ n ≤ A * Real.sqrt (d : ℝ) * (M n d : ℝ) := by
        calc
          (C n d : ℝ) * (Real.sqrt (d : ℝ)) ^ n
              ≤ Real.exp 1 * Real.sqrt ((n + 1 : ℕ) : ℝ) *
                  (Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))) ^ n * ((n + 1 : ℝ) ^ d) := hC
          _ ≤ Real.exp 1 * Real.sqrt ((n + 1 : ℕ) : ℝ) *
                (Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))) ^ n *
                (18 * (n : ℝ) * Real.sqrt (d : ℝ) * (M n d : ℝ)) :=
              mul_le_mul_of_nonneg_left hM (by positivity)
          _ = A * Real.sqrt (d : ℝ) * (M n d : ℝ) := by simp only [A]; ring
      have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd1)
      have hpow_split : (Real.sqrt (d : ℝ)) ^ n =
          (Real.sqrt (d : ℝ)) ^ (n - 1) * Real.sqrt (d : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [hpow_split, ← mul_assoc] at hcomb
      have hcancel : (C n d : ℝ) * (Real.sqrt (d : ℝ)) ^ (n - 1) ≤ A * (M n d : ℝ) :=
        le_of_mul_le_mul_right (by linarith) hsqrt_pos
      rw [sqrt_pow_sub_one n d hn] at hcancel
      have hdiv : (1 / A) * (d : ℝ) ^ (((n : ℝ) - 1) / 2) * (C n d : ℝ) ≤ (M n d : ℝ) := by
        rw [one_div, mul_assoc, inv_mul_le_iff₀ hApos]
        linarith
      calc
        min (1 / A) (1 / B) * (d : ℝ) ^ (((n : ℝ) - 1) / 2) * (C n d : ℝ)
            ≤ (1 / A) * (d : ℝ) ^ (((n : ℝ) - 1) / 2) * (C n d : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
              exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ (M n d : ℝ) := hdiv
    · have hdle : d ≤ n := by omega
      have hd1 : 1 ≤ d := by omega
      have h1M : (1 : ℝ) ≤ (M n d : ℝ) := by exact_mod_cast one_le_M n d
      have hCf : (C n d : ℝ) ≤ ((n.factorial : ℕ) : ℝ) := by
        have h1 : C n d ≤ d.factorial := C_le_factorial n d
        have h2 : d.factorial ≤ n.factorial := Nat.factorial_le hdle
        exact_mod_cast h1.trans h2
      have hdpow : (d : ℝ) ^ (((n : ℝ) - 1) / 2) ≤ (n : ℝ) ^ n := by
        rw [← sqrt_pow_sub_one n d hn]
        have hsq : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
          rw [Real.sqrt_le_iff]
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          exact ⟨by positivity, by nlinarith⟩
        have hdnR : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdle
        have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        calc
          (Real.sqrt (d : ℝ)) ^ (n - 1) ≤ (n : ℝ) ^ (n - 1) :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsq.trans hdnR) (n - 1)
          _ ≤ (n : ℝ) ^ n := pow_le_pow_right₀ hn1R (by omega)
      have hprod : (d : ℝ) ^ (((n : ℝ) - 1) / 2) * (C n d : ℝ) ≤ B := by
        simpa only [B] using mul_le_mul hdpow hCf (Nat.cast_nonneg _) (by positivity)
      have hdivB : (1 / B) * ((d : ℝ) ^ (((n : ℝ) - 1) / 2) * (C n d : ℝ)) ≤ 1 := by
        rw [one_div, inv_mul_le_iff₀ hBpos]
        linarith
      calc
        min (1 / A) (1 / B) * (d : ℝ) ^ (((n : ℝ) - 1) / 2) * (C n d : ℝ)
            ≤ (1 / B) * (d : ℝ) ^ (((n : ℝ) - 1) / 2) * (C n d : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
              exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = (1 / B) * ((d : ℝ) ^ (((n : ℝ) - 1) / 2) * (C n d : ℝ)) := by ring
        _ ≤ 1 := hdivB
        _ ≤ (M n d : ℝ) := h1M

private theorem tendsto_ratio (n : ℕ) (hn : 2 ≤ n) :
    Filter.Tendsto (fun d : ℕ => (M n d : ℝ) / (C n d : ℝ)) Filter.atTop Filter.atTop := by
  obtain ⟨c, hc, hbound⟩ := growth_lower_bound n hn
  have hpow : Filter.Tendsto (fun d : ℕ => (d : ℝ) ^ (((n : ℝ) - 1) / 2))
      Filter.atTop Filter.atTop := by
    have hexp : (0 : ℝ) < ((n : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
  have hcmul : Filter.Tendsto (fun d : ℕ => c * (d : ℝ) ^ (((n : ℝ) - 1) / 2))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc hpow
  refine Filter.tendsto_atTop_mono (fun d => ?_) hcmul
  have hCpos : (0 : ℝ) < (C n d : ℝ) := by exact_mod_cast one_le_C n d
  exact (le_div_iff₀ hCpos).2 (hbound d)

private theorem no_constant (n : ℕ) (hn : 2 ≤ n) (K : ℕ) :
    ∃ d : ℕ, K * C n d < M n d := by
  have ht := tendsto_ratio n hn
  rw [Filter.tendsto_atTop] at ht
  obtain ⟨d, hd⟩ := (ht ((K : ℝ) + 1)).exists
  refine ⟨d, ?_⟩
  have hCpos : (0 : ℝ) < (C n d : ℝ) := by exact_mod_cast one_le_C n d
  have hR : ((K : ℝ) + 1) * (C n d : ℝ) ≤ (M n d : ℝ) := (le_div_iff₀ hCpos).1 hd
  have hltR : (K : ℝ) * (C n d : ℝ) < (M n d : ℝ) := by nlinarith
  exact_mod_cast hltR

private theorem coeff_P_one (d k : ℕ) : ((P 1) ^ d).coeff k = d.choose k := by
  induction d generalizing k with
  | zero =>
    cases k <;> simp [P, Polynomial.coeff_one]
  | succ d ih =>
    rw [coeff_P_pow_succ]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    cases k with
    | zero =>
      simp [ih 0]
    | succ k =>
      simp [ih (k + 1), ih k, Nat.choose_succ_succ, Nat.add_comm]

/-- Part (ii): exact equality `M n d = C n d` for `n ≤ 1`. -/
private theorem eq_of_le_one (n : ℕ) (hn : n ≤ 1) (d : ℕ) : M n d = C n d := by
  have hcases : n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl
  · have hM : M 0 d = 1 := by
      unfold M
      simp [Polynomial.coeff_one]
    have hC : C 0 d = 1 := by
      refine le_antisymm ?_ (one_le_C 0 d)
      unfold C
      refine Finset.sup_le fun k hk => ?_
      have hsum : ∑ i : Fin 1, k i = d := Finset.Nat.mem_antidiagonalTuple.mp hk
      have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin 1)) k
      rw [hsum] at hspec
      have hk0 : k 0 = d := by simpa using hsum
      have hprod : ∏ i : Fin 1, (k i).factorial = d.factorial := by simp [hk0]
      rw [hprod] at hspec
      have h1 : Nat.multinomial Finset.univ k = 1 := by
        have := Nat.factorial_pos d
        nlinarith
      exact le_of_eq h1
    rw [hM, hC]
  · refine le_antisymm ?_ ?_
    · unfold M
      refine Finset.sup_le fun k hk => ?_
      have hkd : k ≤ d := by
        have := Finset.mem_range.mp hk
        omega
      change ((P 1) ^ d).coeff k ≤ C 1 d
      rw [coeff_P_one]
      let f : Fin 2 → ℕ := fun i => if i = 0 then k else d - k
      have hf : f ∈ Finset.Nat.antidiagonalTuple 2 d := by
        rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_two]
        simp [f]
        omega
      have hmult : Nat.multinomial Finset.univ f = d.choose k := by
        have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin 2)) f
        have hsum : ∑ i : Fin 2, f i = d := Finset.Nat.mem_antidiagonalTuple.mp hf
        rw [hsum, Fin.prod_univ_two] at hspec
        have hch := Nat.choose_mul_factorial_mul_factorial hkd
        simp only [f, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at hspec
        have hpos : 0 < k.factorial * (d - k).factorial :=
          Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (d - k))
        nlinarith
      rw [← hmult]
      exact Finset.le_sup (f := fun g => Nat.multinomial Finset.univ g) hf
    · unfold C
      refine Finset.sup_le fun k hk => ?_
      have hsum : ∑ i : Fin 2, k i = d := Finset.Nat.mem_antidiagonalTuple.mp hk
      rw [Fin.sum_univ_two] at hsum
      have hk0 : k 0 ≤ d := by omega
      have hk1 : k 1 = d - k 0 := by omega
      have hmult : Nat.multinomial Finset.univ k = d.choose (k 0) := by
        have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin 2)) k
        rw [Fin.sum_univ_two, hsum, Fin.prod_univ_two, hk1] at hspec
        have hch := Nat.choose_mul_factorial_mul_factorial hk0
        have hpos : 0 < (k 0).factorial * (d - k 0).factorial :=
          Nat.mul_pos (Nat.factorial_pos (k 0)) (Nat.factorial_pos (d - k 0))
        nlinarith
      rw [hmult, ← coeff_P_one d (k 0)]
      exact Finset.le_sup (f := fun j => ((P 1) ^ d).coeff j)
        (Finset.mem_range.mpr (by omega))

theorem OMA.solution : type_of% @OMA.S_mo_103986_c2.main := by
  refine ⟨?_, eq_of_le_one, no_constant, fun n hn => ⟨growth_lower_bound n hn, tendsto_ratio n hn⟩⟩
  intro h
  obtain ⟨d, hd⟩ := no_constant 2 (le_refl 2) ((2 + 1).choose ((2 + 1) / 2))
  exact not_le_of_gt hd (h 2 d)
