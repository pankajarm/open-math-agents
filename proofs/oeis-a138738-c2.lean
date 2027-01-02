import OMAStatements.S_oeis_a138738_c2
import Mathlib

/-!
Part (i) reuses the proof on upstream main (@stevenmdaw-svg, PR #113400; first proof by
@caa1982, PR #32856), with renamed namespaces. Part (ii) derives the coefficient recursion of
the former edition from the chain rule (exp f)' = f' exp f for each cut of the nested exponential.
-/

open OMA.S_oeis_a138738_c2

namespace A138738c2

lemma E0 (m : ℕ) : E m 0 = 1 := by rw [E]

lemma A (m n : ℕ) (hm : 2 ≤ m) : ((E m (n + 1) : ℕ) : ZMod 6) = 0 := by
  rw [ZMod.natCast_eq_zero_iff, E]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_div_of_mul_dvd
      ((Nat.factorial_mul_factorial_dvd_factorial_add _ 3).trans (Nat.factorial_dvd_factorial (by omega)))) _) _) _
  · exact dvd_zero 6

lemma E12 : E 1 2 = 2 := by simp [E, E0]

lemma B (n : ℕ) : ((E 1 (n + 2) : ℕ) : ZMod 6) = 2 * (n + 1) * E 1 n := by
  rw [E, Fin.sum_univ_succ, Fin.sum_univ_succ]
  push_cast
  rw [Finset.sum_eq_zero fun i _ => by simp [A]]
  simp [E0, Nat.factorial]
  ring

lemma F : ∀ k, ((E 1 (k + 3) : ℕ) : ZMod 6) = 0
  | 0 => by rw [B]; simp [E]
  | 1 => by rw [B, E12]; decide
  | k + 2 => by rw [show k + 2 + 3 = k + 3 + 2 from rfl, B, F k, mul_zero]

theorem partI : ∀ n : ℕ, a n ≡ 1 [MOD 6] := by
  intro n
  rw [a, ← ZMod.natCast_eq_natCast_iff]
  induction n with
  | zero => rw [E0]
  | succ n ih =>
    rw [← ih, E, Fin.sum_univ_succ]
    push_cast
    rw [Finset.sum_eq_zero fun i _ => ?_]
    · simp [E0]
    · rcases i with ⟨_ | _ | k, _⟩
      · simp [E]
      · simp [E12, Nat.factorial]
        rw [mul_assoc _ 3, show (3 * 2 : ZMod 6) = 0 from rfl]
        simp
      · simp [F]

/-! ## Part (ii): the nested exponential -/

open PowerSeries Finset

lemma hasSubst_f (L m' : ℕ) : HasSubst (X ^ (m' + 1) * T L (m' + 2) : ℚ⟦X⟧) :=
  HasSubst.of_constantCoeff_zero' (by simp)

lemma T_succ (L m' : ℕ) :
    T (L + 1) (m' + 1) = (exp ℚ).subst (X ^ (m' + 1) * T L (m' + 2)) := rfl

lemma coeff_zero_T_succ (L m' : ℕ) : coeff 0 (T (L + 1) (m' + 1)) = 1 := by
  rw [T_succ]
  have hS := hasSubst_f L m'
  have h1 : (exp ℚ).subst (X ^ (m' + 1) * T L (m' + 2)) =
      (exp ℚ - 1).subst (X ^ (m' + 1) * T L (m' + 2)) + 1 := by
    rw [subst_sub hS, ← coe_substAlgHom hS, map_one]; ring
  have h2 : MvPowerSeries.constantCoeff ((exp ℚ - 1).subst (X ^ (m' + 1) * T L (m' + 2))) = 0 :=
    constantCoeff_subst_eq_zero (by
      have h0 : constantCoeff (X ^ (m' + 1) * T L (m' + 2) : ℚ⟦X⟧) = 0 := by simp
      exact h0) _ (by simp [constantCoeff_exp])
  rw [h1, coeff_zero_eq_constantCoeff_apply, map_add]
  erw [h2]
  simp

lemma deriv_T (L m' : ℕ) :
    d⁄dX ℚ (T (L + 1) (m' + 1)) =
      d⁄dX ℚ (X ^ (m' + 1) * T L (m' + 2)) * T (L + 1) (m' + 1) := by
  rw [T_succ, derivative_subst (hasSubst_f L m'), derivative_exp, mul_comm]

lemma coeff_df (L m' k : ℕ) :
    coeff k (d⁄dX ℚ (X ^ (m' + 1) * T L (m' + 2))) =
      if m' ≤ k then ((k : ℚ) + 1) * coeff (k - m') (T L (m' + 2)) else 0 := by
  rw [coeff_derivative, mul_comm (X ^ (m' + 1)), coeff_mul_X_pow']
  split_ifs with h1 h2 h2
  · rw [show k + 1 - (m' + 1) = k - m' by omega]; ring
  · omega
  · omega
  · simp

lemma cast_div_fact (k m' : ℕ) (h : m' ≤ k) :
    (((k + 1).factorial / (k - m').factorial : ℕ) : ℚ) =
      ((k + 1).factorial : ℚ) / ((k - m').factorial : ℚ) := by
  rw [Nat.cast_div (Nat.factorial_dvd_factorial (by omega))]
  exact_mod_cast (Nat.factorial_pos _).ne'

theorem key : ∀ L m' n : ℕ, n ≤ L →
    (n.factorial : ℚ) * coeff n (T L (m' + 1)) = E m' n := by
  intro L
  induction L with
  | zero =>
    intro m' n hn
    obtain rfl : n = 0 := by omega
    simp [T, E0]
  | succ L ih =>
    intro m' n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
    intro hn
    rcases n with _ | n
    · simp [coeff_zero_T_succ, E0]
    · have h := congrArg (coeff n) (deriv_T L m')
      rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (d⁄dX ℚ (X ^ (m' + 1) * T L (m' + 2))) * coeff j (T (L + 1) (m' + 1)))]
        at h
      rw [E, Fin.sum_univ_eq_sum_range (fun k => if m' ≤ k then
        Nat.choose n k * ((k + 1).factorial / (k - m').factorial) *
          E (m' + 1) (k - m') * E m' (n - k) else 0) (n + 1)]
      push_cast
      rw [Nat.factorial_succ, Nat.cast_mul] at *
      rw [show ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) * coeff (n + 1) (T (L + 1) (m' + 1)) =
          (n.factorial : ℚ) * (coeff (n + 1) (T (L + 1) (m' + 1)) * ((n : ℚ) + 1)) by
            push_cast; ring]
      rw [h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      rw [coeff_df]
      split_ifs with hm
      · have e1 := ih (m' + 1) (k - m') (by omega)
        have e2 := ihn (n - k) (by omega) (by omega)
        have f1 : ((k - m').factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have f2 : ((n - k).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have c1 : coeff (k - m') (T L (m' + 1 + 1)) = E (m' + 1) (k - m') / (k - m').factorial := by
          rw [eq_div_iff f1, mul_comm, e1]
        have c2 : coeff (n - k) (T (L + 1) (m' + 1)) = E m' (n - k) / (n - k).factorial := by
          rw [eq_div_iff f2, mul_comm, e2]
        rw [show m' + 2 = m' + 1 + 1 from rfl, c1, c2, cast_div_fact k m' hm]
        have hc := Nat.choose_mul_factorial_mul_factorial hk'
        have hc' : (n.choose k : ℚ) = n.factorial / (k.factorial * (n - k).factorial) := by
          rw [eq_div_iff (by positivity)]
          exact_mod_cast (by rw [← mul_assoc]; exact hc)
        rw [hc', Nat.factorial_succ k]
        push_cast
        field_simp
      · simp

theorem partII (n L : ℕ) (h : n ≤ L) :
    (n.factorial : ℚ) * PowerSeries.coeff n (T L 1) = a n := key L 0 n h

end A138738c2

open A138738c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a138738_c2.main := by
  refine ⟨partI, partII, fun n L h => ?_⟩
  rw [partII n L h]
  have h6 := partI n
  refine ⟨(a n / 6 : ℕ), ?_⟩
  have : a n = 6 * (a n / 6) + 1 := by
    have := Nat.div_add_mod (a n) 6
    have hm : a n % 6 = 1 := h6
    omega
  exact_mod_cast this
