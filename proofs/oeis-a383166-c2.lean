import OMAStatements.S_oeis_a383166_c2
import Mathlib

-- Proof of the A383166 edition (oeis-a383166-c2).
-- Part (i), Bala's periodicity conjecture: the argument in `A383166c2Proof` below, up to
-- `parent_main`, is reused unchanged (apart from the namespace and the final theorem's name) from
-- the merged proof of oeis-a383166 on upstream main. Its original header comment follows unchanged:
-- Problem oeis-a383166 (Bala: A383165 is eventually periodic modulo every m), shorter proof
-- Credit: @yongukpark
-- Proof: m divides the Stirling number [k,2] for k >= 2m+1, so modulo m only the columns k <= 2m of
-- 2^(n-k) S(n,k) matter; they form a state vector over ZMod m that moves by a fixed map, so it is
-- eventually periodic by pigeonhole.

-- Part (ii), the e.g.f. of the name: proved in `A383166c2New` from Mathlib (`PowerSeries.exp`,
-- `PowerSeries.logOf`, `PowerSeries.coeff_subst'`, the Stirling recurrences); it uses no lemma of
-- the parent proof.

namespace A383166c2Proof

theorem z (m : ℕ) (hm : 0 < m) (k : ℕ) (hk : 2 * m + 1 ≤ k) : (Nat.stirlingFirst k 2 : ZMod m) = 0 := by
  have f : ∀ j, m ≤ j → (j.factorial : ZMod m) = 0 :=
    fun j h => (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_factorial hm h)
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨r, hr⟩ : ∃ r, 2 * m = r + 1 := ⟨2 * m - 1, by omega⟩
    have : ((r + 1 : ℕ) : ZMod m) = 0 := by rw [← hr]; simp
    push_cast at this
    rw [hr, Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_one_right]
    push_cast
    rw [this, f r (by omega)]
    ring
  | succ k hk ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_one_right]
    push_cast at ih ⊢
    rw [ih, f j (by omega)]
    ring

theorem z3 (m : ℕ) (hm : 0 < m) (k : ℕ) (hk : 3 * m + 1 ≤ k) : (Nat.stirlingFirst k 3 : ZMod m) = 0 := by
  have f : ∀ j, m ≤ j → (j.factorial : ZMod m) = 0 :=
    fun j h => (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_factorial hm h)
  induction k, hk using Nat.le_induction with
  | base =>
    have hz2 := z m hm (3 * m) (by omega)
    have h3 : ((3 * m : ℕ) : ZMod m) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 ⟨3, mul_comm _ _⟩
    rw [show 3 * m + 1 = (3 * m) + 1 from rfl, Nat.stirlingFirst_succ_succ]
    push_cast
    push_cast at h3
    rw [hz2, h3]
    ring
  | succ k hk ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.stirlingFirst_succ_succ]
    have hz2 := z m hm (j + 1) (by omega)
    push_cast at ih ⊢
    rw [ih, hz2]
    ring

variable (m : ℕ)

def V (n : ℕ) : Fin (3 * m + 1) → ZMod m := fun k => 2 ^ (n - k) * Nat.stirlingSecond n k

theorem V_succ (n : ℕ) : V m (n + 1) = fun k =>
    if k.val = 0 then 0 else 2 * k.val * V m n k + V m n ⟨k - 1, by omega⟩ := by
  funext ⟨k, hk⟩
  rcases k with _ | j
  · simp [V]
  simp only [V, Nat.stirlingSecond_succ_succ]
  rcases Nat.lt_or_ge n (j + 1) with h | h
  · simp [Nat.stirlingSecond_eq_zero_of_lt h, show n + 1 - (j + 1) = n - j by omega]
  · simp [show n + 1 - (j + 1) = n - (j + 1) + 1 by omega, show n - j = n - (j + 1) + 1 by omega,
      pow_succ]
    ring

end A383166c2Proof

open A383166c2Proof in
theorem A383166c2Proof.parent_main : ∀ m : ℕ, 0 < m →
    ∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → (m : ℤ) ∣ OMA.S_oeis_a383166_c2.a (n + p) - OMA.S_oeis_a383166_c2.a n := by
  intro m hm
  have : NeZero m := ⟨by omega⟩
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (V m)
  wlog hl : i < j generalizing i j
  · exact this j i hij.symm h.symm (by omega)
  have per : ∀ d, V m (i + d + (j - i)) = V m (i + d) := by
    intro d
    induction d with
    | zero => simp [show i + (j - i) = j by omega, h]
    | succ d ih => rw [← add_assoc, add_right_comm, V_succ, ih, V_succ]
  have am : ∀ n, 3 * m ≤ n → ((OMA.S_oeis_a383166_c2.a n : ℤ) : ZMod m) =
      ∑ k : Fin (3 * m + 1), V m n k * (((-1) ^ (k.val + 3) * Nat.stirlingFirst k 3 : ℤ) : ZMod m) := by
    intro n hn
    unfold OMA.S_oeis_a383166_c2.a
    push_cast
    rw [← Finset.sum_range_add_sum_Ico _ (show 3 * m + 1 ≤ n + 1 by omega), Finset.sum_eq_zero
      (s := Finset.Ico _ _) fun k hk => ?_, add_zero, ← Fin.sum_univ_eq_sum_range]
    · simp only [V]
    · rw [z3 m hm k (Finset.mem_Ico.1 hk).1, mul_zero, mul_zero]
  refine ⟨i + 3 * m, j - i, by omega, fun n hn => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ n by omega)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [am _ (by omega), am _ (by omega), per, sub_self]

namespace A383166c2New

open PowerSeries Finset OMA.S_oeis_a383166_c2

theorem cX1 (f : ℚ⟦X⟧) (n : ℕ) :
    coeff n (X * f) = if n = 0 then 0 else coeff (n - 1) f := by
  rcases n with _ | n
  · simp
  · simp [coeff_succ_X_mul]

theorem ode0 (D : ℚ⟦X⟧) (c : ℚ) (hD : d⁄dX ℚ D = C c * D) (h0 : constantCoeff D = 0) : D = 0 := by
  ext n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have := congrArg (coeff n) hD
    rw [coeff_derivative, coeff_C_mul, ih] at this
    simp only [map_zero, mul_zero] at this ⊢
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    exact (mul_eq_zero.mp this).resolve_right hn

theorem geo : (PowerSeries.mk fun n => algebraMap ℚ ℚ ((-1 : ℚ) ^ n)) * (1 + X) = 1 := by
  ext n
  rw [mul_add, mul_one, map_add, coeff_mk, coeff_one]
  rcases n with _ | n
  · simp
  · rw [mul_comm, coeff_succ_X_mul, coeff_mk]; simp [pow_succ]

/-- The e.g.f. of the Stirling numbers of the second kind. -/
theorem stir2 (k n : ℕ) :
    coeff n ((exp ℚ - 1) ^ k) = (k.factorial * Nat.stirlingSecond n k : ℚ) / n.factorial := by
  induction k generalizing n with
  | zero =>
    rcases n with _ | n
    · simp [Nat.stirlingSecond_zero]
    · simp [coeff_one, Nat.stirlingSecond_succ_zero]
  | succ k ih =>
    set E : ℚ⟦X⟧ := PowerSeries.mk fun n =>
      ((k + 1).factorial * Nat.stirlingSecond n (k + 1) : ℚ) / n.factorial with hE
    have hk : (exp ℚ - 1) ^ k = PowerSeries.mk fun n =>
        (k.factorial * Nat.stirlingSecond n k : ℚ) / n.factorial := by
      ext n; rw [ih, coeff_mk]
    have hf : d⁄dX ℚ ((exp ℚ - 1) ^ (k + 1)) =
        C ((k : ℚ) + 1) * ((exp ℚ - 1) ^ (k + 1) + (exp ℚ - 1) ^ k) := by
      rw [derivative_pow, map_sub, derivative_exp, Derivation.map_one_eq_zero, sub_zero,
        show k + 1 - 1 = k by omega]
      rw [show ((k + 1 : ℕ) : ℚ⟦X⟧) = C ((k : ℚ) + 1) by simp [map_add, map_natCast]]
      ring
    have hEd : d⁄dX ℚ E = C ((k : ℚ) + 1) * (E + (exp ℚ - 1) ^ k) := by
      ext n
      rw [coeff_derivative, coeff_C_mul, map_add, hk, hE, coeff_mk, coeff_mk, coeff_mk,
        Nat.stirlingSecond_succ_succ, Nat.factorial_succ n, Nat.factorial_succ k]
      push_cast
      have : (n.factorial : ℚ) ≠ 0 := by positivity
      field_simp
      try ring
    have hD := ode0 ((exp ℚ - 1) ^ (k + 1) - E) ((k : ℚ) + 1)
      (by rw [map_sub, hf, hEd]; ring)
      (by rw [map_sub, map_pow, map_sub, constantCoeff_exp, map_one, sub_self, zero_pow (by omega), hE,
            ← coeff_zero_eq_constantCoeff_apply, coeff_mk, Nat.stirlingSecond_zero_succ]; simp)
    rw [sub_eq_zero] at hD
    rw [hD, hE, coeff_mk]

/-- Signed Stirling numbers of the first kind. -/
def s1 (n m : ℕ) : ℚ := (-1) ^ (n + m) * Nat.stirlingFirst n m

/-- The e.g.f. of the Stirling numbers of the first kind: `log(1+X)^m`. -/
theorem stir1 (m n : ℕ) :
    coeff n (log ℚ ^ m) = (m.factorial * s1 n m) / n.factorial := by
  induction m generalizing n with
  | zero =>
    rcases n with _ | n
    · simp [s1, Nat.stirlingFirst_zero]
    · simp [coeff_one, s1, Nat.stirlingFirst_succ_zero]
  | succ m ih =>
    set T : ℚ⟦X⟧ := PowerSeries.mk fun n => ((m + 1).factorial * s1 n (m + 1)) / n.factorial with hT
    have hm : log ℚ ^ m = PowerSeries.mk fun n => (m.factorial * s1 n m) / n.factorial := by
      ext n; rw [ih, coeff_mk]
    have hf : (1 + X) * d⁄dX ℚ (log ℚ ^ (m + 1)) = C ((m : ℚ) + 1) * log ℚ ^ m := by
      rw [derivative_pow, deriv_log, show m + 1 - 1 = m by omega,
        show ((m + 1 : ℕ) : ℚ⟦X⟧) = C ((m : ℚ) + 1) by simp [map_add, map_natCast]]
      linear_combination (C ((m : ℚ) + 1) * log ℚ ^ m) * geo
    have hTd : (1 + X) * d⁄dX ℚ T = C ((m : ℚ) + 1) * log ℚ ^ m := by
      ext n
      rw [add_mul, one_mul, map_add, cX1, coeff_C_mul, hm, coeff_derivative, hT, coeff_mk, coeff_mk]
      rcases n with _ | n
      · simp only [if_true, add_zero, s1, Nat.stirlingFirst_zero_succ, Nat.stirlingFirst_succ_succ,
          Nat.factorial_succ m]
        push_cast; ring
      · rw [if_neg (by omega), coeff_derivative, coeff_mk, show n + 1 - 1 = n by omega]
        simp only [s1]
        rw [Nat.stirlingFirst_succ_succ (n + 1) m, Nat.factorial_succ (n + 1), Nat.factorial_succ n,
          Nat.factorial_succ m]
        push_cast
        have : (n.factorial : ℚ) ≠ 0 := by positivity
        field_simp
        ring
    have hz : d⁄dX ℚ (log ℚ ^ (m + 1) - T) = 0 := by
      have h1 : (1 + X) * d⁄dX ℚ (log ℚ ^ (m + 1) - T) = 0 := by rw [map_sub, mul_sub, hf, hTd, sub_self]
      have := congrArg (fun f => (PowerSeries.mk fun n => algebraMap ℚ ℚ ((-1 : ℚ) ^ n)) * f) h1
      simp only [mul_zero, ← mul_assoc, geo, one_mul] at this
      exact this
    have hD : log ℚ ^ (m + 1) - T = 0 := by
      apply derivative.ext (by rw [hz, map_zero])
      rw [map_sub, map_pow, constantCoeff_log, zero_pow (by omega), hT, map_zero,
        ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
      simp [s1, Nat.stirlingFirst_zero_succ]
    rw [sub_eq_zero] at hD
    rw [hD, hT, coeff_mk]

theorem egf :
    PowerSeries.mk (fun n => (a n : ℚ) / n.factorial) =
      C (1 / 6 : ℚ) * (logOf (1 + C (1 / 2 : ℚ) * (rescale (2 : ℚ) (exp ℚ) - 1))) ^ 3 := by
  set h : ℚ⟦X⟧ := C (1 / 2 : ℚ) * (rescale (2 : ℚ) (exp ℚ) - 1) with hh
  have hc : constantCoeff h = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hh, coeff_C_mul, map_sub, coeff_rescale, coeff_one, coeff_exp]
    simp
  have hs : HasSubst h := HasSubst.of_constantCoeff_zero' hc
  have hpow : ∀ d n, coeff n (h ^ d) = (1 / 2 : ℚ) ^ d * 2 ^ n *
      ((d.factorial * Nat.stirlingSecond n d : ℚ) / n.factorial) := by
    intro d n
    rw [hh, mul_pow, ← map_pow, coeff_C_mul, show (rescale (2 : ℚ) (exp ℚ) - 1) = rescale (2 : ℚ) (exp ℚ - 1) by
      rw [map_sub, map_one], ← map_pow, coeff_rescale, stir2]
    ring
  ext n
  rw [coeff_mk, coeff_C_mul, logOf_eq, add_sub_cancel_left, ← subst_pow hs, coeff_subst' hs]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · simp only [smul_eq_mul, stir1, hpow, a]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mem_range] at hd
    have hf : (n.factorial : ℚ) ≠ 0 := by positivity
    have hdf : (d.factorial : ℚ) ≠ 0 := by positivity
    have h2 : (2 : ℚ) ^ n = 2 ^ (n - d) * 2 ^ d := by rw [← pow_add]; congr 1; omega
    simp only [s1, Nat.factorial]
    rw [h2]
    simp only [one_div, inv_pow]
    field_simp
    ring
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply hd
    rw [hpow, Nat.stirlingSecond_eq_zero_of_lt (by omega)]
    simp

end A383166c2New

theorem OMA.solution : type_of% @OMA.S_oeis_a383166_c2.main :=
  ⟨A383166c2Proof.parent_main, A383166c2New.egf⟩
