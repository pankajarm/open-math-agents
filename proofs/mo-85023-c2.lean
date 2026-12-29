import OMAStatements.S_mo_85023_c2
import Mathlib

namespace OMA.P_mo_85023_c2

open OMA.S_mo_85023_c2

/-- `Γ(b + k) = (b)_k Γ(b)` for `b > 0`. -/
lemma gamma_add_nat (b : ℝ) (hb : 0 < b) (k : ℕ) :
    Real.Gamma (b + k) = (ascPochhammer ℝ k).eval b * Real.Gamma b := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : b + (k : ℝ) ≠ 0 := by positivity
    rw [ascPochhammer_succ_eval, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hne, ih]
    ring

lemma asc_pos (b : ℝ) (hb : 0 < b) (k : ℕ) : 0 < (ascPochhammer ℝ k).eval b :=
  ascPochhammer_pos k b hb

/-- The rising factorial of `-n` in terms of a binomial coefficient. -/
lemma asc_neg (n k : ℕ) :
    (ascPochhammer ℝ k).eval (-(n : ℝ)) = (-1) ^ k * ((k.factorial : ℝ) * (n.choose k : ℝ)) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

lemma term_eq (n k : ℕ) (b x : ℝ) :
    (ascPochhammer ℝ k).eval (-(n : ℝ)) / (ascPochhammer ℝ k).eval b * x ^ k /
      (k.factorial : ℝ) = (n.choose k : ℝ) * (-x) ^ k / (ascPochhammer ℝ k).eval b := by
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hx : (-x) ^ k = (-1) ^ k * x ^ k := neg_pow x k
  rw [asc_neg, hx]
  field_simp

lemma part1 (m : ℝ) (hm : 0 < m) (hG : ∀ y : ℝ, 0 < y → m ≤ Real.Gamma y) (n : ℕ) (b x : ℝ)
    (hb : 0 < b) : |kummerNeg n b x| ≤ Real.Gamma b / m * (1 + |x|) ^ n := by
  have hGb : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  have hterm : ∀ k ∈ Finset.range (n + 1),
      |(ascPochhammer ℝ k).eval (-(n : ℝ)) / (ascPochhammer ℝ k).eval b * x ^ k /
        (k.factorial : ℝ)| ≤ Real.Gamma b / m * (|x| ^ k * 1 ^ (n - k) * (n.choose k : ℝ)) := by
    intro k _
    have hp := asc_pos b hb k
    have hmk : m ≤ (ascPochhammer ℝ k).eval b * Real.Gamma b := by
      rw [← gamma_add_nat b hb k]
      exact hG _ (by positivity)
    rw [term_eq, abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos hp,
      abs_of_nonneg (Nat.cast_nonneg _), one_pow, mul_one, div_le_iff₀ hp]
    have hc : (0 : ℝ) ≤ (n.choose k : ℝ) * |x| ^ k := by positivity
    have h1 : (n.choose k : ℝ) * |x| ^ k * m ≤
        (n.choose k : ℝ) * |x| ^ k * ((ascPochhammer ℝ k).eval b * Real.Gamma b) :=
      mul_le_mul_of_nonneg_left hmk hc
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm]
    nlinarith
  calc |kummerNeg n b x|
      ≤ ∑ k ∈ Finset.range (n + 1),
          |(ascPochhammer ℝ k).eval (-(n : ℝ)) / (ascPochhammer ℝ k).eval b * x ^ k /
            (k.factorial : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          Real.Gamma b / m * (|x| ^ k * 1 ^ (n - k) * (n.choose k : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = Real.Gamma b / m * (1 + |x|) ^ n := by
        rw [← Finset.mul_sum, add_comm 1 |x|, add_pow]

/-- `Γ ≥ 1/2` on the positive reals, from logarithmic convexity. -/
lemma gamma_half (y : ℝ) (hy : 0 < y) : 1 / 2 ≤ Real.Gamma y := by
  have hconv := Real.convexOn_log_Gamma
  have hG1 : Real.log (Real.Gamma 1) = 0 := by rw [Real.Gamma_one, Real.log_one]
  have hG2 : Real.log (Real.Gamma 2) = 0 := by rw [Real.Gamma_two, Real.log_one]
  have hG3 : Real.log (Real.Gamma 3) = Real.log 2 := by
    have : Real.Gamma 3 = 2 := by
      have h := Real.Gamma_add_one (s := 2) (by norm_num)
      rw [Real.Gamma_two] at h
      rw [show (3 : ℝ) = 2 + 1 by norm_num, h]
      norm_num
    rw [this]
  -- on `[1, 2]`
  have mid : ∀ z : ℝ, 1 ≤ z → z ≤ 2 → 1 / 2 ≤ Real.Gamma z := by
    intro z h1 h2
    have hz : 0 < z := by linarith
    have hpos := Real.Gamma_pos_of_pos hz
    have ht : 0 < 3 - z := by linarith
    have hc := hconv.2 (show z ∈ Set.Ioi (0 : ℝ) from hz) (show (3 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
      (show 0 ≤ 1 / (3 - z) by positivity) (show 0 ≤ (2 - z) / (3 - z) by
        apply div_nonneg <;> linarith) (by field_simp; ring)
    have e : (1 / (3 - z)) • z + ((2 - z) / (3 - z)) • (3 : ℝ) = 2 := by
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [e] at hc
    simp only [Function.comp_apply, smul_eq_mul, hG2, hG3] at hc
    have hlog : -Real.log 2 ≤ Real.log (Real.Gamma z) := by
      have h2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hc' : 0 ≤ Real.log (Real.Gamma z) + (2 - z) * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left hc ht.le
        rw [mul_zero] at this
        have e2 : (3 - z) * (1 / (3 - z) * Real.log (Real.Gamma z) +
            (2 - z) / (3 - z) * Real.log 2) =
            Real.log (Real.Gamma z) + (2 - z) * Real.log 2 := by
          field_simp
        rw [e2] at this
        exact this
      nlinarith
    have : Real.log (1 / 2) ≤ Real.log (Real.Gamma z) := by
      rw [one_div, Real.log_inv]
      exact hlog
    exact (Real.log_le_log_iff (by norm_num) hpos).1 this
  -- on `[2, ∞)`
  have big : ∀ z : ℝ, 2 ≤ z → 1 ≤ Real.Gamma z := by
    intro z h2
    rcases eq_or_lt_of_le h2 with rfl | h2'
    · rw [Real.Gamma_two]
    have hz : 0 < z := by linarith
    have hpos := Real.Gamma_pos_of_pos hz
    have ht : 0 < z - 1 := by linarith
    have hc := hconv.2 (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
      (show z ∈ Set.Ioi (0 : ℝ) from hz)
      (show 0 ≤ (z - 2) / (z - 1) by apply div_nonneg <;> linarith)
      (show 0 ≤ 1 / (z - 1) by positivity) (by field_simp; ring)
    have e : ((z - 2) / (z - 1)) • (1 : ℝ) + (1 / (z - 1)) • z = 2 := by
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [e] at hc
    simp only [Function.comp_apply, smul_eq_mul, hG2, hG1, mul_zero, zero_add] at hc
    have hlog : 0 ≤ Real.log (Real.Gamma z) := by
      have := mul_le_mul_of_nonneg_left hc ht.le
      rw [mul_zero] at this
      have e2 : (z - 1) * (1 / (z - 1) * Real.log (Real.Gamma z)) = Real.log (Real.Gamma z) := by
        field_simp
      rw [e2] at this
      exact this
    have : Real.log 1 ≤ Real.log (Real.Gamma z) := by rw [Real.log_one]; exact hlog
    exact (Real.log_le_log_iff one_pos hpos).1 this
  rcases lt_or_ge y 1 with h | h
  · have h1 : 1 / 2 ≤ Real.Gamma (y + 1) := mid (y + 1) (by linarith) (by linarith)
    rw [Real.Gamma_add_one hy.ne'] at h1
    have hpos := Real.Gamma_pos_of_pos hy
    nlinarith
  · rcases le_or_gt y 2 with h2 | h2
    · exact mid y h h2
    · have := big y h2.le
      linarith

theorem main_proof : type_of% @OMA.S_mo_85023_c2.main := by
  refine ⟨part1, gamma_half, fun n b x hb => ?_⟩
  have h := part1 (1 / 2) (by norm_num) gamma_half n b x hb
  have e : Real.Gamma b / (1 / 2) = 2 * Real.Gamma b := by ring
  rw [e] at h
  exact h

end OMA.P_mo_85023_c2

theorem OMA.solution : type_of% @OMA.S_mo_85023_c2.main := OMA.P_mo_85023_c2.main_proof
