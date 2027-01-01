import OMAStatements.S_arxiv_2312_15521_c2
import Mathlib

namespace W2312_15521

open OMA.S_arxiv_2312_15521_c2

/-- Completing the square: the cost is the optimal cost plus `(r + p b²) (u - u*)²`. -/
theorem cost_eq (a b r p x u : ℝ) (hd : 0 < r + p * b ^ 2) :
    mpcCost a b r p x u = mpcCost a b r p x (mpcPolicy a b r p x) +
      (r + p * b ^ 2) * (u - mpcPolicy a b r p x) ^ 2 := by
  unfold mpcCost mpcPolicy
  field_simp
  ring

end W2312_15521

open OMA.S_arxiv_2312_15521_c2 W2312_15521 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_15521_c2.main := by
  intro a b r hb hr
  have hb2 : 0 < b ^ 2 := by positivity
  have hd : ∀ p : ℝ, 0 ≤ p → 0 < r + p * b ^ 2 := fun p hp => by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p x u hp
    have e := cost_eq a b r p x u (hd p hp)
    refine ⟨?_, ?_⟩
    · rw [e]; have := hd p hp; nlinarith [sq_nonneg (u - mpcPolicy a b r p x)]
    · intro h
      rw [e] at h
      have h2 : (r + p * b ^ 2) * (u - mpcPolicy a b r p x) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 (hd p hp).ne'
      · exact sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3)
  · intro p x hp
    have := (hd p hp).ne'
    unfold mpcPolicy
    field_simp
    ring
  · refine ⟨(|a| * r + 1) / b ^ 2, by positivity, ?_⟩
    have hden : r + (|a| * r + 1) / b ^ 2 * b ^ 2 = r + |a| * r + 1 := by
      field_simp
      ring
    rw [hden, abs_div, abs_mul, abs_of_pos hr, abs_of_pos (by positivity : (0:ℝ) < r + |a| * r + 1),
      div_lt_one (by positivity)]
    nlinarith [abs_nonneg a]
  · intro K hK hpos
    have hab : a - K * b ≠ 0 := sub_ne_zero.mpr hK
    refine ⟨K * r / (b * (a - K * b)), ?_, ?_⟩
    · have : K * r / (b * (a - K * b)) = r * (K / (b * (a - K * b))) := by ring
      rw [this]; exact mul_nonneg hr.le hpos
    · intro x
      unfold mpcPolicy
      have hden : r + K * r / (b * (a - K * b)) * b ^ 2 = r * a / (a - K * b) := by
        field_simp; ring
      have hra : r * a ≠ 0 ∨ r * a = 0 := by tauto
      rcases hra with hra | hra
      · have ha : a ≠ 0 := right_ne_zero_of_mul hra
        rw [hden]
        field_simp
      · have ha : a = 0 := by
          rcases mul_eq_zero.mp hra with h | h
          · exact absurd h hr.ne'
          · exact h
        subst ha
        have hK0 : K = 0 := by
          have : K / (b * (0 - K * b)) = -(K / (K * b ^ 2)) := by ring
          by_contra hK0
          rw [this] at hpos
          have : K / (K * b ^ 2) = 1 / b ^ 2 := by field_simp
          rw [this] at hpos
          have : 0 < 1 / b ^ 2 := by positivity
          linarith
        subst hK0
        simp
