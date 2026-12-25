import OMAStatements.S_arxiv_1907_09056
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09056.main := by
  intro a c0 c1 c2 b ha hc hb
  rintro ⟨a0, a1, h0, h1, h⟩
  have key : ∀ z : ℝ, z ∈ Set.Icc (-1:ℝ) 1 →
      (a * (c0 + c1 * b) - (a*c2*b) * z^2)^2 * (1 + a1 * z^2) = a0^2 := by
    intro z hz
    have e := h z hz
    have hz2 : z^2 ≤ 1 := by
      have := hz.1
      have := hz.2
      nlinarith
    have hpos : 0 < 1 + a1 * z^2 := by
      have := sq_nonneg z
      rcases le_or_gt 0 a1 with h2 | h2
      · have := mul_nonneg h2 this
        linarith
      · have := mul_le_mul_of_nonpos_left hz2 h2.le
        linarith
    have hs : Real.sqrt (1 + a1 * z^2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    rw [eq_div_iff hs] at e
    have e2 : a * (c0 + c1 * b) - (a*c2*b) * z^2 = a * (c0 + (c1 - c2 * z ^ 2) * b) := by ring
    rw [e2, ← e, mul_pow (a * (c0 + (c1 - c2 * z ^ 2) * b)) (Real.sqrt (1 + a1 * z^2)), Real.sq_sqrt hpos.le]
  have hQ : a*c2*b ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' hc.ne') hb
  generalize a*c2*b = Q at key hQ
  generalize a * (c0 + c1 * b) = P at key
  have k0 := key 0 (by constructor <;> norm_num)
  have k1 := key (1/4) (by constructor <;> norm_num)
  have k2 := key (1/2) (by constructor <;> norm_num)
  have k3 := key 1 (by constructor <;> norm_num)
  norm_num at k0 k1 k2 k3
  have f1 : a1 * P^2 - 2*P*Q + (Q^2 - 2*P*Q*a1) * (1/16) + a1*Q^2 * (1/16)^2 = 0 := by
    linear_combination 16 * k1 - 16 * k0
  have f2 : a1 * P^2 - 2*P*Q + (Q^2 - 2*P*Q*a1) * (1/4) + a1*Q^2 * (1/4)^2 = 0 := by
    linear_combination 4 * k2 - 4 * k0
  have f3 : a1 * P^2 - 2*P*Q + (Q^2 - 2*P*Q*a1) + a1*Q^2 = 0 := by
    linear_combination k3 - k0
  have g : a1 * Q^2 = 0 := by
    linear_combination (64/45 : ℝ) * f3 - (64/9 : ℝ) * f2 + (256/45 : ℝ) * f1
  have ha1 : a1 = 0 := by
    rcases mul_eq_zero.1 g with h | h
    · exact h
    · exact absurd h (pow_ne_zero 2 hQ)
  subst ha1
  have : Q^2 = 0 := by
    linear_combination (16/3 : ℝ) * f2 - (16/3 : ℝ) * f1
  exact hQ (pow_eq_zero_iff two_ne_zero |>.1 this)
