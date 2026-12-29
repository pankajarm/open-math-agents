import OMAStatements.S_oeis_a394578_c2

/-!
Proof outline. The polynomial 1 - c * prod_{k < n} (x - (k + 2)) with
c = 1 / prod_{k < n} (-(k + 1)) has degree at most n, vanishes at 1 and equals 1 at
2, ..., n + 1, so it is p(n, x). Its value at n + 1/2 is 1 - R(n), where R(0) = 1 and
R(n + 1) = R(n) (1/2 - n)/(n + 1). Hence a(n) = 2^(2n-1) (1 - R(n)). Mathar's recurrence
follows by substituting three steps of the recursion for R. Since |R(n)| ≤ 1/(n + 1), R(n)
tends to 0 and a(n+1)/a(n) = 4 (1 - R(n+1))/(1 - R(n)) tends to 4.
-/

namespace OMA.P_oeis_a394578_c2

open OMA.S_oeis_a394578_c2
open Polynomial Finset

/-- The ratio sequence. -/
noncomputable def R : ℕ → ℝ
  | 0 => 1
  | n + 1 => R n * (1 / 2 - (n : ℝ)) / ((n : ℝ) + 1)

noncomputable def F (n : ℕ) : ℝ := ∏ k ∈ range n, (-((k : ℝ) + 1))

noncomputable def E (n : ℕ) : ℝ := ∏ k ∈ range n, ((n : ℝ) + 1 / 2 - ((k : ℝ) + 2))

/-- The explicit form of the interpolating polynomial. -/
noncomputable def q (n : ℕ) : Polynomial ℝ :=
  1 - C (1 / F n) * ∏ k ∈ range n, (X - C ((k : ℝ) + 2))

theorem F_ne (n : ℕ) : F n ≠ 0 := by
  unfold F
  rw [prod_ne_zero_iff]
  intro k _
  have : (0 : ℝ) ≤ k := by positivity
  linarith

theorem eval_q (n : ℕ) (x : ℝ) :
    (q n).eval x = 1 - (1 / F n) * ∏ k ∈ range n, (x - ((k : ℝ) + 2)) := by
  simp [q, eval_prod]

theorem p_eq (n : ℕ) : p n = q n := by
  unfold p
  symm
  apply Lagrange.eq_interpolate_of_eval_eq
  · intro i _ j _ h
    simpa using h
  · have h1 : (q n).natDegree ≤ n := by
      unfold q
      refine (natDegree_sub_le _ _).trans ?_
      rw [natDegree_one]
      refine max_le (Nat.zero_le n) ?_
      refine (natDegree_C_mul_le _ _).trans ?_
      refine (natDegree_prod_le _ _).trans ?_
      have hd : ∀ k ∈ range n, (X - C ((k : ℝ) + 2)).natDegree = 1 :=
        fun k _ => natDegree_X_sub_C _
      rw [sum_congr rfl hd]
      simp
    have h2 : (q n).degree ≤ (n : WithBot ℕ) := degree_le_of_natDegree_le h1
    refine lt_of_le_of_lt h2 ?_
    rw [card_range]
    exact_mod_cast Nat.lt_succ_self n
  · intro i hi
    rw [eval_q]
    have hi' : i < n + 1 := mem_range.mp hi
    by_cases h0 : i = 0
    · subst h0
      rw [if_pos rfl]
      have : ∏ k ∈ range n, (((0 : ℕ) : ℝ) + 1 - ((k : ℝ) + 2)) = F n := by
        unfold F
        apply prod_congr rfl
        intro k _
        push_cast
        ring
      rw [this, one_div, inv_mul_cancel₀ (F_ne n)]
      ring
    · rw [if_neg h0]
      have : ∏ k ∈ range n, ((i : ℝ) + 1 - ((k : ℝ) + 2)) = 0 := by
        apply prod_eq_zero (i := i - 1) (mem_range.mpr (by omega))
        have : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          simp
        rw [this]
        ring
      rw [this]
      ring

theorem E_succ (n : ℕ) : E (n + 1) = E n * ((n : ℝ) - 1 / 2) := by
  unfold E
  rw [prod_range_succ']
  congr 1
  · apply prod_congr rfl
    intro k _
    push_cast
    ring
  · push_cast
    ring

theorem F_succ (n : ℕ) : F (n + 1) = F n * (-((n : ℝ) + 1)) := by
  unfold F
  rw [prod_range_succ]

theorem EF (n : ℕ) : E n / F n = R n := by
  induction n with
  | zero => simp [E, F, R]
  | succ n ih =>
    rw [E_succ, F_succ, R, ← ih]
    have h1 := F_ne n
    have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- The closed form of a(n) through R. -/
theorem a_eq (n : ℕ) : a n = (2 : ℝ) ^ (2 * (n : ℤ) - 1) * (1 - R n) := by
  unfold a
  rw [p_eq, eval_q]
  have : ∏ k ∈ range n, ((n : ℝ) + 1 / 2 - ((k : ℝ) + 2)) = E n := rfl
  rw [this, ← EF]
  congr 1
  field_simp

theorem pow_succ' (n : ℕ) :
    (2 : ℝ) ^ (2 * ((n + 1 : ℕ) : ℤ) - 1) = 4 * (2 : ℝ) ^ (2 * (n : ℤ) - 1) := by
  rw [show 2 * ((n + 1 : ℕ) : ℤ) - 1 = (2 * (n : ℤ) - 1) + 2 by push_cast; ring,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num
  ring

theorem R_bound (n : ℕ) : |R n| ≤ 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    rw [R, abs_div, abs_mul]
    have hn : (0 : ℝ) ≤ n := by positivity
    have h1 : |(n : ℝ) + 1| = (n : ℝ) + 1 := abs_of_pos (by positivity)
    rw [h1, div_le_div_iff₀ (by positivity) (by push_cast; positivity)]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp [R]
      norm_num [abs_of_pos]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
      have h2 : |1 / 2 - (n : ℝ)| = (n : ℝ) - 1 / 2 := by
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [h2]
      have h3 : |R n| * ((n : ℝ) + 1) ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at ih
        exact ih
      have h4 : 0 ≤ |R n| := abs_nonneg _
      push_cast
      nlinarith

theorem R_tendsto : Filter.Tendsto R Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  rw [Real.norm_eq_abs]
  exact R_bound n

theorem main' :
    Filter.Tendsto (fun n : ℕ => a (n + 1) / a n) Filter.atTop (nhds 4) ∧
    ∀ n : ℕ, 3 ≤ n →
      (n : ℝ) * a n + 2 * (-2 * (n : ℝ) + 1) * a (n - 1) + 16 * (-(n : ℝ) + 3) * a (n - 2)
        + 32 * (2 * (n : ℝ) - 7) * a (n - 3) = 0 := by
  constructor
  · have h1 : ∀ n : ℕ, a (n + 1) / a n = 4 * ((1 - R (n + 1)) / (1 - R n)) := by
      intro n
      rw [a_eq, a_eq, pow_succ']
      have hp : (2 : ℝ) ^ (2 * (n : ℤ) - 1) ≠ 0 := zpow_ne_zero _ (by norm_num)
      rw [mul_assoc, mul_comm 4, mul_assoc, mul_div_mul_left _ _ hp]
      ring
    rw [show (fun n : ℕ => a (n + 1) / a n) = fun n : ℕ => 4 * ((1 - R (n + 1)) / (1 - R n)) from
      funext h1]
    have hR1 : Filter.Tendsto (fun n : ℕ => R (n + 1)) Filter.atTop (nhds 0) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr R_tendsto
    have hnum : Filter.Tendsto (fun n : ℕ => 1 - R (n + 1)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hR1
    have hden : Filter.Tendsto (fun n : ℕ => 1 - R n) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub R_tendsto
    have hq := hnum.div hden (by norm_num)
    have h4 := hq.const_mul 4
    simpa using h4
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
      show m + 3 - 3 = m by omega]
    rw [a_eq (m + 3), a_eq (m + 2), a_eq (m + 1), a_eq m]
    rw [show ((m + 3 : ℕ)) = (m + 2) + 1 from rfl, pow_succ' (m + 2),
      show ((m + 2 : ℕ)) = (m + 1) + 1 from rfl, pow_succ' (m + 1), pow_succ' m]
    have r1 : R (m + 1) = R m * (1 / 2 - (m : ℝ)) / ((m : ℝ) + 1) := rfl
    have r2 : R (m + 1 + 1) = R (m + 1) * (1 / 2 - ((m + 1 : ℕ) : ℝ)) / (((m + 1 : ℕ) : ℝ) + 1) := rfl
    have r3 : R (m + 1 + 1 + 1) =
        R (m + 1 + 1) * (1 / 2 - ((m + 1 + 1 : ℕ) : ℝ)) / (((m + 1 + 1 : ℕ) : ℝ) + 1) := rfl
    rw [r3, r2, r1]
    have hm : (0 : ℝ) ≤ m := by positivity
    have e1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have e2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    have e3 : (m : ℝ) + 1 + 1 + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

end OMA.P_oeis_a394578_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a394578_c2.main := OMA.P_oeis_a394578_c2.main'
