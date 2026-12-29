import OMAStatements.S_oeis_a065919_c2

/-!
Proof of the corrected Bala identity for A065919.

Write E for the exponential generating function of a(n), F for the denominator series and G for
the ordinary generating function of A059304. Then F' = E. The termwise identity
T(n+2,k+1) = T(n,k+1) + 4(2n+3) T(n+1,k) for the summands of a(n) gives the recurrence
a(n+2) = 4(2n+3) a(n+1) + a(n), which says (1 - 8x) E' = 4E + F. The central binomial recurrence
gives (1 - 8x) G' = 4G. Hence E^2 (1 - 8x) - F^2 and G^2 (1 - 8x) have derivative zero, so they
are the constants 0 and 1. It follows that E^2 = (G F)^2, and since E + G F has constant term 2,
E = G F.
-/

namespace OMA.P_oeis_a065919_c2

open OMA.S_oeis_a065919_c2 PowerSeries

/-- The summand of a(n) as a rational number, zero beyond k = n. -/
noncomputable def T (n k : ℕ) : ℚ :=
  if k ≤ n then ((n + k).factorial : ℚ) / (((n - k).factorial : ℚ) * (k.factorial : ℚ)) * 2 ^ k
  else 0

theorem a_cast (n : ℕ) : (a n : ℚ) = ∑ k ∈ Finset.range (n + 1), T n k := by
  unfold a
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hd : (n - k).factorial * k.factorial ∣ (n + k).factorial := by
    have h1 : k.factorial * (n - k).factorial ∣ n.factorial :=
      Nat.factorial_mul_factorial_dvd_factorial hk'
    have h2 : n.factorial ∣ (n + k).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right n k)
    rw [mul_comm]
    exact h1.trans h2
  have hne : (((n - k).factorial * k.factorial : ℕ) : ℚ) ≠ 0 := by
    have := Nat.factorial_pos (n - k)
    have := Nat.factorial_pos k
    positivity
  rw [T, if_pos hk', Nat.cast_mul, Nat.cast_div hd hne]
  push_cast
  ring

theorem T_zero (n : ℕ) : T n 0 = 1 := by
  have h := Nat.factorial_pos n
  have h' : (n.factorial : ℚ) ≠ 0 := by positivity
  simp [T, h']

theorem T_gt (n k : ℕ) (h : n < k) : T n k = 0 := by
  rw [T, if_neg (by omega)]

theorem T_rec (n k : ℕ) :
    T (n + 2) (k + 1) = T n (k + 1) + 4 * (2 * (n : ℚ) + 3) * T (n + 1) k := by
  rcases Nat.lt_or_ge k n with h | h
  · obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k + 1), by omega⟩
    rw [T, T, T, if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    have e1 : k + 1 + d + 2 + (k + 1) = (2 * k + d + 2) + 1 + 1 := by omega
    have e2 : k + 1 + d + 2 - (k + 1) = d + 1 + 1 := by omega
    have e3 : k + 1 + d + (k + 1) = 2 * k + d + 2 := by omega
    have e4 : k + 1 + d - (k + 1) = d := by omega
    have e5 : k + 1 + d + 1 + k = 2 * k + d + 2 := by omega
    have e6 : k + 1 + d + 1 - k = d + 1 + 1 := by omega
    rw [e1, e2, e3, e4, e5, e6]
    simp only [Nat.factorial_succ]
    have h1 : ((2 * k + d + 2).factorial : ℚ) ≠ 0 := by
      have := Nat.factorial_pos (2 * k + d + 2); positivity
    have h2 : (d.factorial : ℚ) ≠ 0 := by
      have := Nat.factorial_pos d; positivity
    have h3 : (k.factorial : ℚ) ≠ 0 := by
      have := Nat.factorial_pos k; positivity
    push_cast
    field_simp
    ring
  · rcases Nat.lt_or_ge n k with h' | h'
    · rcases Nat.lt_or_ge (n + 1) k with h'' | h''
      · rw [T_gt _ _ (by omega), T_gt _ _ (by omega), T_gt _ _ (by omega)]; ring
      · have hk : k = n + 1 := by omega
        subst hk
        rw [T_gt n _ (by omega), T, T, if_pos (by omega), if_pos (by omega)]
        have e1 : n + 2 + (n + 1 + 1) = (2 * n + 2) + 1 + 1 := by omega
        have e2 : n + 2 - (n + 1 + 1) = 0 := by omega
        have e3 : n + 1 + (n + 1) = 2 * n + 2 := by omega
        have e4 : n + 1 - (n + 1) = 0 := by omega
        rw [e1, e2, e3, e4]
        simp only [Nat.factorial_succ, Nat.factorial_zero]
        have h1 : ((2 * n + 2).factorial : ℚ) ≠ 0 := by
          have := Nat.factorial_pos (2 * n + 2); positivity
        have h3 : (n.factorial : ℚ) ≠ 0 := by
          have := Nat.factorial_pos n; positivity
        push_cast
        field_simp
        ring
    · have hk : k = n := by omega
      subst hk
      rw [T_gt k _ (by omega), T, T, if_pos (by omega), if_pos (by omega)]
      have e1 : k + 2 + (k + 1) = (2 * k + 1) + 1 + 1 := by omega
      have e2 : k + 2 - (k + 1) = 1 := by omega
      have e3 : k + 1 + k = 2 * k + 1 := by omega
      have e4 : k + 1 - k = 1 := by omega
      rw [e1, e2, e3, e4]
      simp only [Nat.factorial_succ]
      have h1 : ((2 * k + 1).factorial : ℚ) ≠ 0 := by
        have := Nat.factorial_pos (2 * k + 1); positivity
      have h3 : (k.factorial : ℚ) ≠ 0 := by
        have := Nat.factorial_pos k; positivity
      push_cast
      field_simp
      ring

/-- The three-term recurrence of the Bessel polynomial values. -/
theorem a_rec (n : ℕ) :
    (a (n + 2) : ℚ) = 4 * (2 * (n : ℚ) + 3) * (a (n + 1) : ℚ) + (a n : ℚ) := by
  rw [a_cast, a_cast, a_cast]
  rw [Finset.sum_range_succ' (fun k => T (n + 2) k) (n + 2), T_zero]
  have hs : ∑ k ∈ Finset.range (n + 2), T (n + 2) (k + 1) =
      ∑ k ∈ Finset.range (n + 2), T n (k + 1) +
        4 * (2 * (n : ℚ) + 3) * ∑ k ∈ Finset.range (n + 2), T (n + 1) k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => T_rec n k)
  rw [hs]
  have h0 : ∑ k ∈ Finset.range (n + 2), T n (k + 1) + 1 = ∑ k ∈ Finset.range (n + 1), T n k := by
    rw [Finset.sum_range_succ (fun k => T n (k + 1)) (n + 1), T_gt n (n + 1 + 1) (by omega),
      Finset.sum_range_succ (fun k => T n (k + 1)) n, T_gt n (n + 1) (by omega),
      Finset.sum_range_succ' (fun k => T n k) n, T_zero]
    ring
  linarith

theorem a_zero : a 0 = 1 := by decide
theorem a_one : a 1 = 5 := by decide

/-- A059304(n) = 2^n * C(2n, n). -/
theorem g_eq (n : ℕ) : A059304 n = 2 ^ n * Nat.centralBinom n := by
  unfold A059304
  have hd : n.factorial ^ 2 ∣ (2 * n).factorial := by
    have := Nat.factorial_mul_factorial_dvd_factorial_add n n
    rw [← two_mul, ← sq] at this
    exact this
  rw [Nat.mul_div_assoc _ hd, Nat.centralBinom_eq_two_mul_choose,
    Nat.choose_eq_factorial_div_factorial (by omega)]
  have e : 2 * n - n = n := by omega
  rw [e, sq]

theorem g_rec (n : ℕ) :
    ((n : ℚ) + 1) * (A059304 (n + 1) : ℚ) = (8 * (n : ℚ) + 4) * (A059304 n : ℚ) := by
  rw [g_eq, g_eq]
  have h := Nat.succ_mul_centralBinom_succ n
  have h' : ((n : ℚ) + 1) * (Nat.centralBinom (n + 1) : ℚ) =
      2 * (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) := by exact_mod_cast h
  push_cast
  rw [pow_succ]
  linear_combination (2 : ℚ) ^ n * 2 * h'

theorem main' :
    PowerSeries.mk (fun n => (a n : ℚ) / (n.factorial : ℚ)) *
        (1 + PowerSeries.X * PowerSeries.mk (fun n => (a n : ℚ) / ((n + 1).factorial : ℚ)))⁻¹ =
      PowerSeries.mk (fun n => (A059304 n : ℚ)) := by
  set E : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ) / (n.factorial : ℚ)) with hEd
  set F : PowerSeries ℚ :=
    1 + PowerSeries.X * PowerSeries.mk (fun n => (a n : ℚ) / ((n + 1).factorial : ℚ)) with hFd
  set G : PowerSeries ℚ := PowerSeries.mk (fun n => (A059304 n : ℚ)) with hGd
  have c8 : (8 : PowerSeries ℚ) = C (8 : ℚ) := (map_ofNat (C (R := ℚ)) 8).symm
  have c4 : (4 : PowerSeries ℚ) = C (4 : ℚ) := (map_ofNat (C (R := ℚ)) 4).symm
  have hfac : ∀ n : ℕ, (n.factorial : ℚ) ≠ 0 := fun n => by
    have := Nat.factorial_pos n; positivity
  -- F' = E
  have hF : derivative ℚ F = E := by
    ext n
    rw [coeff_derivative, hFd, hEd, map_add, coeff_succ_X_mul, coeff_mk, coeff_mk]
    have h1 : coeff (n + 1) (1 : PowerSeries ℚ) = 0 := by
      rw [coeff_one, if_neg (by omega)]
    rw [h1, Nat.factorial_succ]
    have := hfac n
    push_cast
    field_simp
    ring
  -- (1 - 8x) E' = 4 E + F
  have hE : (1 - 8 * X) * derivative ℚ E = 4 * E + F := by
    have e : (1 - 8 * X) * derivative ℚ E =
        derivative ℚ E - C (8 : ℚ) * (X * derivative ℚ E) := by rw [c8]; ring
    rw [e, c4]
    ext n
    rcases n with _ | n
    · rw [map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_zero_X_mul, coeff_derivative, hEd,
        hFd, map_add, coeff_zero_X_mul, coeff_mk, coeff_mk, coeff_zero_eq_constantCoeff_apply,
        map_one, a_zero, a_one]
      norm_num
    · rw [map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_derivative,
        coeff_derivative, hEd, hFd, map_add, coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_mk]
      have h1 : coeff (n + 1) (1 : PowerSeries ℚ) = 0 := by
        rw [coeff_one, if_neg (by omega)]
      rw [h1, a_rec n]
      simp only [Nat.factorial_succ]
      have := hfac n
      push_cast
      field_simp
      ring
  -- (1 - 8x) G' = 4 G
  have hG : (1 - 8 * X) * derivative ℚ G = 4 * G := by
    have e : (1 - 8 * X) * derivative ℚ G =
        derivative ℚ G - C (8 : ℚ) * (X * derivative ℚ G) := by rw [c8]; ring
    rw [e, c4]
    ext n
    rcases n with _ | n
    · rw [map_sub, coeff_C_mul, coeff_C_mul, coeff_zero_X_mul, coeff_derivative, hGd, coeff_mk,
        coeff_mk]
      have := g_rec 0
      push_cast at this ⊢
      linarith
    · rw [map_sub, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_derivative,
        coeff_derivative, hGd, coeff_mk, coeff_mk]
      have := g_rec (n + 1)
      push_cast at this ⊢
      linarith
  have hX : derivative ℚ (1 - 8 * X : PowerSeries ℚ) = -8 := by
    rw [c8, map_sub, Derivation.leibniz, derivative_C, derivative_X, derivative_one]
    simp
  -- E^2 (1 - 8x) = F^2
  have hQ : E ^ 2 * (1 - 8 * X) - F ^ 2 = 0 := by
    have hd : derivative ℚ (E ^ 2 * (1 - 8 * X) - F ^ 2) = derivative ℚ (0 : PowerSeries ℚ) := by
      rw [map_sub, Derivation.leibniz, derivative_pow, derivative_pow, hX, hF, map_zero]
      simp only [smul_eq_mul]
      push_cast
      linear_combination 2 * E * hE
    refine derivative.ext hd ?_
    rw [map_sub, map_mul, map_pow, map_pow, map_sub, map_mul, hFd, hEd]
    simp [a_zero]
  -- G^2 (1 - 8x) = 1
  have hR : G ^ 2 * (1 - 8 * X) = 1 := by
    have hd : derivative ℚ (G ^ 2 * (1 - 8 * X)) = derivative ℚ (1 : PowerSeries ℚ) := by
      rw [Derivation.leibniz, derivative_pow, hX, derivative_one]
      simp only [smul_eq_mul]
      push_cast
      linear_combination 2 * G * hG
    refine derivative.ext hd ?_
    rw [map_mul, map_pow, map_sub, map_mul, hGd]
    have : A059304 0 = 1 := by decide
    simp [this]
  have h8 : (1 - 8 * X : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    rw [c8] at this
    simp at this
  have hsq : (E - G * F) * (E + G * F) = 0 := by
    have : (E - G * F) * (E + G * F) * (1 - 8 * X) = 0 := by
      linear_combination hQ - F ^ 2 * hR
    exact (mul_eq_zero.mp this).resolve_right h8
  have hplus : E + G * F ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    rw [hEd, hGd, hFd] at this
    have h0 : A059304 0 = 1 := by decide
    simp [a_zero, h0] at this
  have hEGF : E = G * F := by
    have := (mul_eq_zero.mp hsq).resolve_right hplus
    exact sub_eq_zero.mp this
  have hFc : constantCoeff F ≠ 0 := by
    rw [hFd]; simp
  rw [hEGF, mul_assoc, PowerSeries.mul_inv_cancel F hFc, mul_one]

end OMA.P_oeis_a065919_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a065919_c2.main := OMA.P_oeis_a065919_c2.main'
