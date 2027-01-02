import OMAStatements.S_arxiv_2011_09615_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2011_09615_c2

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09615_c2.main := by
  intro c r x y hr hc norm hy
  let A := (c+r)*y-1
  let C := (c+r)*y-x^2-y^2
  have top : 0 < (c+r)*y := mul_pos (by linarith) hy
  have factor : A*C-x^2 = (c+r)*y*(r^2-x^2-(y-c)^2) := by
    unfold A C
    linarith [congrArg (fun a : ℝ => a*((c+r)*y-y^2)) norm]
  constructor
  · rintro ⟨bot, h⟩
    have poly (z : ℝ) : 0 ≤ A*z^2 + 2*x*z + C := by
      unfold A C
      linarith [h z]
    have ha : 0 ≤ A := by
      unfold A
      linarith [mul_le_mul_of_nonneg_left bot (show 0 ≤ c+r by linarith)]
    have det : 0 ≤ A*C-x^2 := by
      rcases ha.eq_or_lt with h0|hp
      · by_cases hx : x = 0
        · rw [← h0, hx]
          simp
        · have hq := poly (-(C+1)/(2*x))
          have e : 2*x*(-(C+1)/(2*x)) = -(C+1) := by field_simp
          rw [← h0, zero_mul, e] at hq
          linarith
      · have hq := mul_nonneg hp.le (poly (-x/A))
        have e : A*(A*(-x/A)^2 + 2*x*(-x/A) + C) = A*C-x^2 := by
          field_simp
          ring
        exact e ▸ hq
    rw [factor] at det
    exact le_of_mul_le_mul_left (by linarith) top
  · intro disk
    have bot : c-r ≤ y := by nlinarith [sq_nonneg x]
    have high : y ≤ c+r := by nlinarith [sq_nonneg x]
    have ha : 0 ≤ A := by
      unfold A
      linarith [mul_le_mul_of_nonneg_left bot (show 0 ≤ c+r by linarith)]
    have hC : 0 ≤ C := by
      unfold C
      linarith [mul_le_mul_of_nonneg_left high (show 0 ≤ c-r by linarith)]
    have det : 0 ≤ A*C-x^2 := by
      rw [factor]
      exact mul_nonneg top.le (by linarith)
    refine ⟨bot, ?_⟩
    intro z
    have poly : 0 ≤ A*z^2 + 2*x*z + C := by
      rcases ha.eq_or_lt with h0|hp
      · rw [← h0] at det ⊢
        have hx : x = 0 := by nlinarith
        simpa [hx] using hC
      · apply le_of_mul_le_mul_left _ hp
        linarith [sq_nonneg (A*z+x)]
    unfold A C at poly
    linarith
