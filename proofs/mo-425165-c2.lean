import OMAStatements.S_mo_425165_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_425165_c2

private theorem koszul (a b c : ℝ) (u v w : V) :
    2 * g (conn a b c u v) w =
      g (bracket a b c u v) w - g (bracket a b c v w) u + g (bracket a b c w u) v := by
  simp only [conn, g, bracket]
  ring

private theorem gapX (a b c : ℝ) :
    ric a b c X X + ric a b c Z Z = (a+c)*(b-a+c) := by
  simp only [ric, curvature, conn, bracket, X, Y, Z,
    mul_zero, zero_mul, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero]
  ring

private theorem gapY (a b c : ℝ) :
    ric a b c Y Y + ric a b c Z Z = (b+c)*(a-b+c) := by
  simp only [ric, curvature, conn, bracket, X, Y, Z,
    mul_zero, zero_mul, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_425165_c2.main := by
  intro a b c ha hb hc
  have gap : c^2 < ric a b c X X + ric a b c Z Z ∨ c^2 < ric a b c Y Y + ric a b c Z Z := by
    rcases le_total a b with h|h
    · left
      rw [gapX]
      linarith only [mul_pos ha hc,
        mul_nonneg (le_of_lt (add_pos ha hc)) (sub_nonneg.mpr h)]
    · right
      rw [gapY]
      linarith only [mul_pos hb hc,
        mul_nonneg (le_of_lt (add_pos hb hc)) (sub_nonneg.mpr h)]
  refine ⟨koszul a b c, gap, ?_⟩
  rintro ⟨k, hk⟩
  rw [hk X X, hk Y Y, hk Z Z] at gap
  simp only [g, X, Y, Z] at gap
  rcases gap with h|h <;> linarith only [sq_nonneg c, h]
