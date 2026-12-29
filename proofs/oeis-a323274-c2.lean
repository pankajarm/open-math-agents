import OMAStatements.S_oeis_a323274_c2
import Mathlib

namespace OMA.P_oeis_a323274_c2

open OMA.S_oeis_a323274_c2

/-- The tail e - 1/0! - ... - 1/n!. -/
noncomputable def R (n : ℕ) : ℝ := Real.exp 1 - ∑ k ∈ Finset.range (n + 1), 1 / (k.factorial : ℝ)

/-- The scaled tail (n+1)! R(n) = 1 + 1/(n+2) + 1/((n+2)(n+3)) + ... -/
noncomputable def t (n : ℕ) : ℝ := ((n + 1).factorial : ℝ) * R n

noncomputable def c (n : ℕ) : ℝ := 1 / R n

lemma a_def (n : ℕ) : a n = ⌈c n⌉ := rfl

lemma R_nonneg (n : ℕ) : 0 ≤ R n := by
  have h := Real.sum_le_exp_of_nonneg (x := 1) zero_le_one (n + 1)
  simp only [one_pow] at h
  unfold R
  linarith

lemma R_succ (n : ℕ) : R n = 1 / ((n + 1).factorial : ℝ) + R (n + 1) := by
  unfold R
  rw [Finset.sum_range_succ _ (n + 1)]
  ring

lemma fpos (n : ℕ) : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _

lemma t_succ (n : ℕ) : t n = 1 + t (n + 1) / ((n : ℝ) + 2) := by
  unfold t
  have h1 := fpos n
  have h2 : ((n + 1 + 1).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ (n + 1)]
    push_cast
    ring
  rw [R_succ n, h2]
  field_simp

lemma t_ge_one (n : ℕ) : 1 ≤ t n := by
  rw [t_succ]
  have : 0 ≤ t (n + 1) := mul_nonneg (fpos (n + 1)).le (R_nonneg _)
  have h2 : 0 ≤ t (n + 1) / ((n : ℝ) + 2) := by positivity
  linarith

lemma t_le (n : ℕ) : t n ≤ ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
  have h := Real.exp_bound' (x := 1) zero_le_one le_rfl (n := n + 1) (Nat.succ_pos n)
  simp only [one_pow, one_mul] at h
  have h1 := fpos n
  have h2 : R n ≤ ((n : ℝ) + 2) / (((n + 1).factorial : ℝ) * ((n : ℝ) + 1)) := by
    unfold R
    have h3 : (((n + 1 : ℕ) : ℝ) + 1) / (((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ)) =
        ((n : ℝ) + 2) / (((n + 1).factorial : ℝ) * ((n : ℝ) + 1)) := by
      push_cast
      ring
    rw [h3] at h
    linarith
  unfold t
  calc _ ≤ ((n + 1).factorial : ℝ) * (((n : ℝ) + 2) / (((n + 1).factorial : ℝ) * ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left h2 h1.le
    _ = _ := by field_simp

lemma t_le_two (n : ℕ) : t n ≤ 2 := by
  refine (t_le n).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma R_pos (n : ℕ) : 0 < R n := by
  have h := t_ge_one n
  unfold t at h
  by_contra h0
  have := mul_nonpos_of_nonneg_of_nonpos (fpos n).le (not_lt.mp h0)
  linarith

lemma c_pos (n : ℕ) : 0 < c n := one_div_pos.mpr (R_pos n)

lemma c_eq (n : ℕ) : c n = ((n + 1).factorial : ℝ) / t n := by
  unfold c t
  have h1 := (fpos n).ne'
  have h2 := (R_pos n).ne'
  field_simp

/-- The ratio of the unrounded terms. -/
noncomputable def q (n : ℕ) : ℝ := 1 + ((n : ℝ) + 2) / t (n + 1)

lemma c_succ (n : ℕ) : c (n + 1) = q n * c n := by
  have h1 := t_ge_one n
  have h2 := t_ge_one (n + 1)
  have h3 := t_succ n
  have h4 : ((n + 1 + 1).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ (n + 1)]
    push_cast
    ring
  have h0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h5 : t (n + 1) = ((n : ℝ) + 2) * (t n - 1) := by
    rw [h3]; field_simp; ring
  have h6 : (0 : ℝ) < t n - 1 := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos h0.le (not_lt.mp h)
    linarith
  have h7 : t n ≠ 0 := by linarith
  have h8 := h6.ne'
  rw [c_eq, c_eq, h4, q, h5]
  field_simp
  ring

lemma fact_big (n : ℕ) (hn : 6 ≤ n) :
    4 * ((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2 ≤ ((n + 1).factorial : ℝ) := by
  have h : 4 * (n + 4) * (n + 3) ^ 2 ≤ (n + 1).factorial := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [Nat.factorial_succ]
      calc 4 * (n + 1 + 4) * (n + 1 + 3) ^ 2 ≤ (n + 1 + 1) * (4 * (n + 4) * (n + 3) ^ 2) := by
            nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 4)]
        _ ≤ _ := Nat.mul_le_mul_left _ ih
  exact_mod_cast h

lemma c_big (n : ℕ) (hn : 6 ≤ n) : 2 * ((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2 ≤ c n := by
  rw [c_eq, le_div_iff₀ (by linarith [t_ge_one n])]
  have h1 := fact_big n hn
  have h2 := t_le_two n
  have h3 : (0 : ℝ) ≤ 2 * ((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2 := by positivity
  calc _ ≤ 2 * ((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2 * 2 := mul_le_mul_of_nonneg_left h2 h3
    _ = 4 * ((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2 := by ring
    _ ≤ _ := h1

lemma q_lower (n : ℕ) :
    (n : ℝ) + 2 + ((n : ℝ) + 5) / (2 * ((n : ℝ) + 3) ^ 2) ≤ q n := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 := t_le (n + 1 + 1)
  have h2 := t_succ (n + 1)
  have h3 := t_ge_one (n + 1)
  have h4 := t_le_two (n + 1)
  push_cast at h1 h2
  have h5 : t (n + 1) ≤ 1 + ((n : ℝ) + 4) / ((n : ℝ) + 3) ^ 2 := by
    rw [h2]
    have : t (n + 1 + 1) / ((n : ℝ) + 1 + 2) ≤
        (((n : ℝ) + 1 + 1 + 2) / ((n : ℝ) + 1 + 1 + 1)) / ((n : ℝ) + 1 + 2) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have h6 : (((n : ℝ) + 1 + 1 + 2) / ((n : ℝ) + 1 + 1 + 1)) / ((n : ℝ) + 1 + 2) =
        ((n : ℝ) + 4) / ((n : ℝ) + 3) ^ 2 := by
      field_simp
      ring
    linarith
  unfold q
  have h7 : ((n : ℝ) + 1) + ((n : ℝ) + 5) / (2 * ((n : ℝ) + 3) ^ 2) ≤ ((n : ℝ) + 2) / t (n + 1) := by
    rw [le_div_iff₀ (by linarith)]
    have h8 : ((n : ℝ) + 1) * t (n + 1) ≤
        ((n : ℝ) + 1) * (1 + ((n : ℝ) + 4) / ((n : ℝ) + 3) ^ 2) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    have h9 : ((n : ℝ) + 5) / (2 * ((n : ℝ) + 3) ^ 2) * t (n + 1) ≤
        ((n : ℝ) + 5) / (2 * ((n : ℝ) + 3) ^ 2) * 2 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h10 : ((n : ℝ) + 1) * (1 + ((n : ℝ) + 4) / ((n : ℝ) + 3) ^ 2) +
        ((n : ℝ) + 5) / (2 * ((n : ℝ) + 3) ^ 2) * 2 = (n : ℝ) + 2 := by
      field_simp
      ring
    rw [add_mul]
    linarith
  linarith

lemma q_upper (n : ℕ) : q n ≤ (n : ℝ) + 2 + 2 / ((n : ℝ) + 4) := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 := t_succ (n + 1)
  have h3 := t_ge_one (n + 1 + 1)
  push_cast at h2
  have h5 : ((n : ℝ) + 4) / ((n : ℝ) + 3) ≤ t (n + 1) := by
    rw [h2]
    have : 1 / ((n : ℝ) + 1 + 2) ≤ t (n + 1 + 1) / ((n : ℝ) + 1 + 2) :=
      div_le_div_of_nonneg_right h3 (by positivity)
    have h6 : ((n : ℝ) + 4) / ((n : ℝ) + 3) = 1 + 1 / ((n : ℝ) + 1 + 2) := by
      field_simp
      ring
    linarith
  unfold q
  have h7 : ((n : ℝ) + 2) / t (n + 1) ≤ ((n : ℝ) + 2) / (((n : ℝ) + 4) / ((n : ℝ) + 3)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) h5
  have h8 : 1 + ((n : ℝ) + 2) / (((n : ℝ) + 4) / ((n : ℝ) + 3)) =
      (n : ℝ) + 2 + 2 / ((n : ℝ) + 4) := by
    field_simp
    ring
  linarith

/-- The unrounded ratios grow by less than 1, with room 1/(2(n+3)^2). -/
lemma q_diff (n : ℕ) : q (n + 1) - q n ≤ 1 - 1 / (2 * ((n : ℝ) + 3) ^ 2) := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set s := t (n + 1 + 1) with hs
  have hs1 : 1 ≤ s := t_ge_one _
  have hs0 : 0 < s := by linarith
  have h1 := t_succ (n + 1)
  have h2 := t_succ (n + 1 + 1)
  have h3 := t_succ (n + 1 + 1 + 1)
  have h4 := t_succ (n + 1 + 1 + 1 + 1)
  have h5 := t_ge_one (n + 1 + 1 + 1 + 1 + 1)
  push_cast at h1 h2 h3 h4
  rw [← hs] at h1 h2
  set N : ℝ := (n : ℝ) + 3 with hN
  have hN3 : 3 ≤ N := by linarith
  have e1 : (n : ℝ) + 1 + 2 = N := by rw [hN]; ring
  have e2 : (n : ℝ) + 1 + 1 + 2 = N + 1 := by rw [hN]; ring
  have e3 : (n : ℝ) + 1 + 1 + 1 + 2 = N + 2 := by rw [hN]; ring
  have e4 : (n : ℝ) + 1 + 1 + 1 + 1 + 2 = N + 3 := by rw [hN]; ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  set L : ℝ := 1 + (1 + (1 + 1 / (N + 3)) / (N + 2)) / (N + 1) with hL
  have hLs : L ≤ s := by
    have g4 : 1 + 1 / (N + 3) ≤ t (n + 1 + 1 + 1 + 1) := by
      rw [h4]
      have := div_le_div_of_nonneg_right h5 (show (0 : ℝ) ≤ N + 3 by linarith)
      linarith
    have g3 : 1 + (1 + 1 / (N + 3)) / (N + 2) ≤ t (n + 1 + 1 + 1) := by
      rw [h3]
      have := div_le_div_of_nonneg_right g4 (show (0 : ℝ) ≤ N + 2 by linarith)
      linarith
    rw [h2]
    have := div_le_div_of_nonneg_right g3 (show (0 : ℝ) ≤ N + 1 by linarith)
    linarith
  have hL1 : 1 ≤ L := by
    rw [hL]
    have : (0 : ℝ) ≤ (1 + (1 + 1 / (N + 3)) / (N + 2)) / (N + 1) := by positivity
    linarith
  set k : ℝ := 1 - 1 / (2 * N ^ 2) with hk
  have hk0 : 0 ≤ k := by
    have : 1 / (2 * N ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  have hgL : 0 ≤ k * L ^ 2 + (k * N + N ^ 2 - 2 * N) * L - N ^ 2 := by
    have : k * L ^ 2 + (k * N + N ^ 2 - 2 * N) * L - N ^ 2 =
        ((n : ℝ) ^ 7 + 35 * (n : ℝ) ^ 6 + 539 * (n : ℝ) ^ 5 + 4611 * (n : ℝ) ^ 4 +
          23188 * (n : ℝ) ^ 3 + 67527 * (n : ℝ) ^ 2 + 104066 * (n : ℝ) + 64433) /
          (2 * ((n : ℝ) + 3) ^ 2 * ((n : ℝ) + 4) ^ 2 * ((n : ℝ) + 5) ^ 2 * ((n : ℝ) + 6) ^ 2) := by
      have a1 : N + 1 = (n : ℝ) + 4 := by rw [hN]; ring
      have a2 : N + 2 = (n : ℝ) + 5 := by rw [hN]; ring
      have a3 : N + 3 = (n : ℝ) + 6 := by rw [hN]; ring
      rw [hk, hL, a1, a2, a3, hN]
      field_simp
      ring
    rw [this]
    positivity
  have hgs : 0 ≤ k * s ^ 2 + (k * N + N ^ 2 - 2 * N) * s - N ^ 2 := by
    have c1 : 0 ≤ k * N + N ^ 2 - 2 * N := by nlinarith [mul_nonneg hk0 (show (0 : ℝ) ≤ N by linarith)]
    have c2 : k * L ^ 2 ≤ k * s ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hk0
    have c3 := mul_le_mul_of_nonneg_left hLs c1
    linarith
  have hq1 : q (n + 1) = 1 + N / s := by
    unfold q
    push_cast
    rw [e1]
  have hq : q n = 1 + N * (N - 1) / (N + s) := by
    unfold q
    rw [h1, show (n : ℝ) + 2 = N - 1 by rw [hN]; ring]
    have : (0 : ℝ) < N + s := by linarith
    field_simp
  rw [hq1, hq]
  have hNs : 0 < N + s := by linarith
  have : 1 - 1 / (2 * N ^ 2) - (1 + N / s - (1 + N * (N - 1) / (N + s))) =
      (k * s ^ 2 + (k * N + N ^ 2 - 2 * N) * s - N ^ 2) / (s * (N + s)) := by
    rw [← hk]
    field_simp
    ring
  have h9 : 0 ≤ (k * s ^ 2 + (k * N + N ^ 2 - 2 * N) * s - N ^ 2) / (s * (N + s)) := by positivity
  linarith

lemma a_ge (n : ℕ) : c n ≤ (a n : ℝ) := by rw [a_def]; exact Int.le_ceil _

lemma a_lt (n : ℕ) : (a n : ℝ) < c n + 1 := by rw [a_def]; exact Int.ceil_lt_add_one _

lemma a_pos (n : ℕ) : (0 : ℝ) < a n := (c_pos n).trans_le (a_ge n)

lemma ratio_big (n : ℕ) (hn : 6 ≤ n) : (n : ℝ) + 2 < r n ∧ r n < (n : ℝ) + 3 := by
  have h0 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := c_big n hn
  have hc0 := c_pos n
  have hs := c_succ n
  have ha := a_pos n
  unfold r
  constructor
  · rw [lt_div_iff₀ ha]
    have h1 := q_lower n
    have h2 : ((n : ℝ) + 2) ≤ ((n : ℝ) + 5) / (2 * ((n : ℝ) + 3) ^ 2) * c n := by
      calc (n : ℝ) + 2 ≤ ((n : ℝ) + 5) * ((n : ℝ) + 4) := by nlinarith
        _ = ((n : ℝ) + 5) / (2 * ((n : ℝ) + 3) ^ 2) * (2 * ((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h1 hc0.le
    rw [← hs, add_mul] at h3
    have h4 := a_ge (n + 1)
    have h5 := mul_lt_mul_of_pos_left (a_lt n) (show (0 : ℝ) < (n : ℝ) + 2 by linarith)
    linarith
  · rw [div_lt_iff₀ ha]
    have h1 := q_upper n
    have h2 : 2 / ((n : ℝ) + 4) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h3 := mul_le_mul_of_nonneg_right (h1.trans (add_le_add_right h2 _)) hc0.le
    rw [← hs] at h3
    have h4 := a_lt (n + 1)
    have h5 := mul_le_mul_of_nonneg_left (a_ge n) (show (0 : ℝ) ≤ (n : ℝ) + 3 by linarith)
    have h6 : 2 ≤ c n := by nlinarith [sq_nonneg ((n : ℝ) + 3)]
    linarith

lemma diff_big (n : ℕ) (hn : 6 ≤ n) : r (n + 1) - r n < 1 := by
  have h0 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := c_big n hn
  have hc0 := c_pos n
  have hc1 := c_pos (n + 1)
  have hs := c_succ n
  have hs1 := c_succ (n + 1)
  have hq1 : 1 ≤ q n := by
    have := q_lower n
    have h2 : 0 ≤ ((n : ℝ) + 5) / (2 * ((n : ℝ) + 3) ^ 2) := by positivity
    linarith
  have hq2 : q n < (n : ℝ) + 3 := by
    have := q_upper n
    have h2 : 2 / ((n : ℝ) + 4) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have h1 : r (n + 1) ≤ q (n + 1) + 1 / c n := by
    unfold r
    calc (a (n + 1 + 1) : ℝ) / a (n + 1) ≤ (c (n + 1 + 1) + 1) / a (n + 1) :=
          div_le_div_of_nonneg_right (a_lt _).le (a_pos _).le
      _ ≤ (c (n + 1 + 1) + 1) / c (n + 1) :=
          div_le_div_of_nonneg_left (by linarith [c_pos (n + 1 + 1)]) hc1 (a_ge _)
      _ = q (n + 1) + 1 / c (n + 1) := by rw [hs1]; field_simp
      _ ≤ q (n + 1) + 1 / c n := by
          have : c n ≤ c (n + 1) := by rw [hs]; nlinarith
          have := one_div_le_one_div_of_le hc0 this
          linarith
  have h2 : q n - q n / c n ≤ r n := by
    unfold r
    rw [le_div_iff₀ (a_pos n)]
    have h3 := a_ge (n + 1)
    have h4 : 0 ≤ q n - q n / c n := by
      have : q n / c n ≤ q n := div_le_self (by linarith) (by nlinarith [sq_nonneg ((n : ℝ) + 3)])
      linarith
    have h5 := mul_le_mul_of_nonneg_left (a_lt n).le h4
    have h6 : (q n - q n / c n) * (c n + 1) = q n * c n - q n / c n := by
      field_simp
      ring
    have h7 : 0 ≤ q n / c n := by positivity
    linarith
  have h3 := q_diff n
  have h4 : 1 / c n + q n / c n < 1 / (2 * ((n : ℝ) + 3) ^ 2) := by
    rw [← add_div, div_lt_div_iff₀ hc0 (by positivity)]
    have h5 : (1 + q n) * (2 * ((n : ℝ) + 3) ^ 2) <
        ((n : ℝ) + 4) * (2 * ((n : ℝ) + 3) ^ 2) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    linarith
  linarith

/-- Reading off a term from the 20-digit value of e. -/
lemma a_val (n : ℕ) (m : ℤ) (S : ℝ) (hS : ∑ k ∈ Finset.range (n + 1), 1 / (k.factorial : ℝ) = S)
    (h1 : ((m : ℝ) - 1) * (363916618873 / 133877442384 + 1 / 10 ^ 20 - S) < 1)
    (h2 : 1 ≤ (m : ℝ) * (363916618873 / 133877442384 - 1 / 10 ^ 20 - S)) (h3 : (1 : ℝ) ≤ m) :
    a n = m := by
  have he := abs_le.mp Real.exp_one_near_20
  have hR := R_pos n
  have hRd : R n = Real.exp 1 - S := by rw [← hS]; rfl
  rw [a_def, Int.ceil_eq_iff]
  unfold c
  constructor
  · rw [lt_div_iff₀ hR]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by linarith)) h1
    rw [hRd]; linarith [he.2]
  · rw [div_le_iff₀ hR]
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [hRd]; linarith [he.1]

lemma a3 : a 3 = 20 := by
  refine a_val 3 20 _ rfl ?_ ?_ ?_ <;> norm_num [Finset.sum_range_succ, Nat.factorial]
lemma a4 : a 4 = 101 := by
  refine a_val 4 101 _ rfl ?_ ?_ ?_ <;> norm_num [Finset.sum_range_succ, Nat.factorial]
lemma a5 : a 5 = 620 := by
  refine a_val 5 620 _ rfl ?_ ?_ ?_ <;> norm_num [Finset.sum_range_succ, Nat.factorial]
lemma a6 : a 6 = 4420 := by
  refine a_val 6 4420 _ rfl ?_ ?_ ?_ <;> norm_num [Finset.sum_range_succ, Nat.factorial]
lemma a7 : a 7 = 35894 := by
  refine a_val 7 35894 _ rfl ?_ ?_ ?_ <;> norm_num [Finset.sum_range_succ, Nat.factorial]

lemma ratio (n : ℕ) (hn : 3 ≤ n) : (n : ℝ) + 2 < r n ∧ r n < (n : ℝ) + 3 := by
  by_cases h : 6 ≤ n
  · exact ratio_big n h
  · have h' : n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases h' with rfl | rfl | rfl
    · norm_num [r, a3, a4]
    · norm_num [r, a4, a5]
    · norm_num [r, a5, a6]

end OMA.P_oeis_a323274_c2

open OMA.S_oeis_a323274_c2 OMA.P_oeis_a323274_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a323274_c2.main := by
  refine ⟨ratio, fun n hn => ⟨?_, ?_⟩, ?_⟩
  · have h1 := (ratio n (by omega)).2
    have h2 := (ratio (n + 1) (by omega)).1
    push_cast at h2
    linarith
  · by_cases h : 6 ≤ n
    · exact diff_big n h
    · have h' : n = 4 ∨ n = 5 := by omega
      rcases h' with rfl | rfl
      · norm_num [r, a4, a5, a6]
      · norm_num [r, a5, a6, a7]
  · norm_num [r, a3, a4, a5]
