import OMAStatements.S_oeis_a307663_c2
import Mathlib

/-
Parent part (the helpers c, shift, c_succ, inner, outer, closed, a_eq and the proof parent_rec):
copied unchanged from the parent proof proofs/oeis-a307663.lean now on the upstream default branch
(git blob 4bf3eecec8022d4d103738c31b779828ac39fcfe), filed by @semyonfox in PR 190723, which
edited @synrize's version (PR 186088) of the proof first filed by @Solfanbtc (PR 27538).
Only the namespace changed. The e.g.f. part below is new.
-/

namespace Lane2A307663

open OMA.S_oeis_a307663_c2

/-- Helper: `c i = Sum_{j=1..i} binomial(i,j)/j`, indexed over `range`. -/
def c (i : ℕ) : ℚ := ∑ j ∈ Finset.range i, (i.choose (j + 1) : ℚ) / ((j : ℚ) + 1)

lemma shift (f : ℕ → ℚ) (i : ℕ) :
    ∑ j ∈ Finset.Icc 1 i, f j = ∑ j ∈ Finset.range i, f (j + 1) := by
  induction i with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma c_succ (i : ℕ) : c (i + 1) = c i + (2 ^ (i + 1) - 1) / ((i : ℚ) + 1) := by
  have h1 : ∀ j ∈ Finset.range (i + 1),
      (((i + 1).choose (j + 1) : ℕ) : ℚ) / ((j : ℚ) + 1)
        = (i.choose j : ℚ) / ((j : ℚ) + 1) + (i.choose (j + 1) : ℚ) / ((j : ℚ) + 1) := by
    intro j _
    rw [Nat.choose_succ_succ', Nat.cast_add, add_div]
  have h2 : ∀ j ∈ Finset.range (i + 1),
      (i.choose j : ℚ) / ((j : ℚ) + 1) = ((i + 1).choose (j + 1) : ℚ) / ((i : ℚ) + 1) := by
    intro j _
    have h0 : (i + 1) * i.choose j = (i + 1).choose (j + 1) * (j + 1) :=
      Nat.add_one_mul_choose_eq i j
    have hq : ((i : ℚ) + 1) * (i.choose j : ℚ) = ((i + 1).choose (j + 1) : ℚ) * ((j : ℚ) + 1) := by
      exact_mod_cast h0
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination hq
  have h3 : (∑ j ∈ Finset.range (i + 1), ((i + 1).choose (j + 1) : ℚ)) = 2 ^ (i + 1) - 1 := by
    have h4 := Nat.sum_range_choose (i + 1)
    rw [Finset.sum_range_succ'] at h4
    simp only [Nat.choose_zero_right] at h4
    have h5 : ((∑ j ∈ Finset.range (i + 1), (i + 1).choose (j + 1) : ℕ) : ℚ) + 1
        = 2 ^ (i + 1) := by exact_mod_cast h4
    push_cast at h5
    linarith
  unfold c
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_congr rfl h2,
    ← Finset.sum_div, h3,
    Finset.sum_range_succ (fun j => (i.choose (j + 1) : ℚ) / ((j : ℚ) + 1)),
    Nat.choose_succ_self]
  simp only [Nat.cast_zero, zero_div, add_zero]
  ring

lemma inner (i : ℕ) :
    ∑ j ∈ Finset.Icc 1 i, (i.choose j : ℚ) * (i : ℚ) / (j : ℚ) = (i : ℚ) * c i := by
  rw [shift]
  unfold c
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  push_cast
  ring

lemma outer (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 i, (i.choose j : ℚ) * (i : ℚ) / (j : ℚ)
      = ∑ i ∈ Finset.range n, ((i : ℚ) + 1) * c (i + 1) := by
  rw [shift]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [inner]
  push_cast
  ring

lemma closed (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i : ℚ) + 1) * c (i + 1)
      = (n : ℚ) * ((n : ℚ) + 1) / 2 * c n - ((n : ℚ) - 2) * 2 ^ n - 2
        + (n : ℚ) * ((n : ℚ) - 1) / 4 := by
  induction n with
  | zero => norm_num [c]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, c_succ]
    push_cast
    field_simp (disch := positivity)
    ring

lemma a_eq (n : ℕ) :
    a n = ((n - 1).factorial : ℚ) * ((n : ℚ) * ((n : ℚ) + 1) / 2 * c n
      - ((n : ℚ) - 2) * 2 ^ n - 2 + (n : ℚ) * ((n : ℚ) - 1) / 4) := by
  unfold a
  rw [outer n, closed n]


/-- The parent's theorem (Israel's recurrence), proof copied unchanged. -/
theorem parent_rec : ∀ n : ℕ, 1 ≤ n →
    2 * ((n : ℚ) + 3) * ((n : ℚ) + 2) * (n : ℚ) * ((n : ℚ) - 2) * a n
      - ((n : ℚ) + 3) * (5 * (n : ℚ) ^ 2 - 6 * (n : ℚ) - 17) * a (n + 1)
      + (4 * (n : ℚ) ^ 2 - (n : ℚ) - 29) * a (n + 2)
      - ((n : ℚ) - 3) * a (n + 3) = 0 := by
  intro n _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 + 2 = m + 1 + 1 + 1 by omega, show m + 1 + 3 = m + 1 + 1 + 1 + 1 by omega]
  rw [a_eq (m + 1), a_eq (m + 1 + 1), a_eq (m + 1 + 1 + 1), a_eq (m + 1 + 1 + 1 + 1)]
  simp only [Nat.add_sub_cancel, Nat.factorial_succ]
  rw [c_succ (m + 1 + 1 + 1), c_succ (m + 1 + 1), c_succ (m + 1)]
  push_cast
  field_simp (disch := positivity)
  ring

/-! ### The e.g.f. -/

/-- The coefficients of the e.g.f.: `a(m+1)/(m+1)!` in closed form. -/
lemma f_succ (m : ℕ) : a (m + 1) / ((m + 1).factorial : ℚ)
    = (((m : ℚ) + 1) * ((m : ℚ) + 2) / 2 * c (m + 1) - ((m : ℚ) - 1) * 2 ^ (m + 1) - 2
        + ((m : ℚ) + 1) * (m : ℚ) / 4) / ((m : ℚ) + 1) := by
  rw [a_eq, Nat.factorial_succ]
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

lemma a_zero : a 0 = 0 := by simp [a]

lemma a_one : a 1 = 1 := by
  rw [a_eq]; norm_num [c]

lemma a_two : a 2 = 6 := by
  rw [a_eq]; norm_num [c, Finset.sum_range_succ]

/-- `log(1 - x) - log(1 - 2x) = Sum_{m >= 1} (2^m - 1) x^m / m`. -/
lemma logdiff : logOneSub 1 - logOneSub 2
    = PowerSeries.mk fun m => if m = 0 then (0 : ℚ) else (2 ^ m - 1) / (m : ℚ) := by
  ext m
  simp only [logOneSub, map_sub, PowerSeries.coeff_mk]
  split_ifs
  · simp
  · ring

/-- The e.g.f. with denominators cleared, coefficient by coefficient. -/
lemma core : PowerSeries.C (4 : ℚ) * egf - PowerSeries.C (8 : ℚ) * (PowerSeries.X * egf)
      + PowerSeries.C (4 : ℚ) * (PowerSeries.X * (PowerSeries.X * egf))
    = PowerSeries.C (10 : ℚ) * (logOneSub 1 - logOneSub 2)
      - PowerSeries.C (16 : ℚ) * (PowerSeries.X * (logOneSub 1 - logOneSub 2))
      + PowerSeries.C (8 : ℚ) * (PowerSeries.X * (PowerSeries.X * (logOneSub 1 - logOneSub 2)))
      - PowerSeries.C (6 : ℚ) * PowerSeries.X
      + PowerSeries.C (5 : ℚ) * (PowerSeries.X * PowerSeries.X) := by
  rw [logdiff]
  ext n
  rcases n with _ | _ | _ | k
  · simp [egf, a_zero]
  · simp [egf, a_zero, PowerSeries.coeff_X, a_one]
    norm_num
  · simp [egf, a_zero, PowerSeries.coeff_X, a_one, a_two]
    norm_num
  · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, egf,
      PowerSeries.coeff_mk, PowerSeries.coeff_X]
    rw [show k + 2 = k + 1 + 1 from rfl]
    rw [f_succ (k + 1 + 1), f_succ (k + 1), f_succ k]
    simp only [show k + 1 + 1 + 1 ≠ 0 by omega, show k + 1 + 1 ≠ 0 by omega,
      show k + 1 ≠ 0 by omega, show k + 1 + 1 + 1 ≠ 1 by omega, show k + 1 + 1 ≠ 1 by omega,
      if_false]
    rw [c_succ (k + 1 + 1), c_succ (k + 1)]
    push_cast
    field_simp
    ring

/-- Israel's e.g.f., with the two power series inverses. -/
theorem egf_thm :
    egf = (4 * PowerSeries.X ^ 2 - 8 * PowerSeries.X + 5) * logOneSub 1
          * (2 * (PowerSeries.X - 1) ^ 2)⁻¹
        - (4 * PowerSeries.X ^ 2 - 8 * PowerSeries.X + 5) * logOneSub 2
          * (2 * (PowerSeries.X - 1) ^ 2)⁻¹
        + PowerSeries.X * (-6 + 5 * PowerSeries.X) * (4 * (PowerSeries.X - 1) ^ 2)⁻¹ := by
  have hc : 4 * (PowerSeries.X - 1) ^ 2 * egf
      = 2 * (4 * PowerSeries.X ^ 2 - 8 * PowerSeries.X + 5) * (logOneSub 1 - logOneSub 2)
        + PowerSeries.X * (-6 + 5 * PowerSeries.X) := by
    have h := core
    simp only [map_ofNat] at h
    linear_combination h
  have h2 : (2 * (PowerSeries.X - 1) ^ 2 : PowerSeries ℚ) * (2 * (PowerSeries.X - 1) ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      rw [map_mul, map_pow, map_sub, PowerSeries.constantCoeff_X, map_one,
        map_ofNat PowerSeries.constantCoeff 2]
      norm_num)
  have h4 : (4 * (PowerSeries.X - 1) ^ 2 : PowerSeries ℚ) * (4 * (PowerSeries.X - 1) ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      rw [map_mul, map_pow, map_sub, PowerSeries.constantCoeff_X, map_one,
        map_ofNat PowerSeries.constantCoeff 4]
      norm_num)
  linear_combination (-egf) * h4 + (4 * (PowerSeries.X - 1) ^ 2 : PowerSeries ℚ)⁻¹ * hc
    + (4 * PowerSeries.X ^ 2 - 8 * PowerSeries.X + 5) * (logOneSub 1 - logOneSub 2)
      * ((2 * (PowerSeries.X - 1) ^ 2 : PowerSeries ℚ)⁻¹ * h4
        - 2 * (4 * (PowerSeries.X - 1) ^ 2 : PowerSeries ℚ)⁻¹ * h2)

end Lane2A307663

theorem OMA.solution : type_of% @OMA.S_oeis_a307663_c2.main :=
  ⟨Lane2A307663.egf_thm, Lane2A307663.parent_rec⟩
