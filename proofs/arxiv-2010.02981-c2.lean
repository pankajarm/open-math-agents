import OMAStatements.S_arxiv_2010_02981_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2010_02981_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_02981_c2.main := by
  intro c x r hc hr hs
  refine ⟨?_, ?_⟩
  · intro t
    linarith
  dsimp only
  have one : 1 ≤ r := by nlinarith [sq_nonneg x]
  by_cases h : x = 0
  · subst x
    have h1 : r = 1 := by nlinarith
    simp [h1]
  have xx : 0 < x^2 := sq_pos_of_ne_zero h
  have gt : 1 < r := by nlinarith
  have m : c ≤ mass c 1 := by
    unfold mass
    linarith [le_max_left (c-1+1) (0:ℝ), le_max_right (c-1-1) (0:ℝ)]
  suffices H : mass c r * (c^2+c^2) < mass c 1 * ((c+x)^2+(c-x)^2) from
    ⟨H.le, iff_of_false H.ne h⟩
  by_cases pos : 0 ≤ c-1-r
  · have e : mass c r = mass c 1 := by
      unfold mass
      rw [max_eq_left (by linarith : 0 ≤ c-1+r), max_eq_left pos,
        max_eq_left (by linarith : 0 ≤ c-1+1), max_eq_left (by linarith : 0 ≤ c-1-1)]
      ring
    rw [e]
    exact mul_lt_mul_of_pos_left (by linarith) (hc.trans_le m)
  · have q : c*(r-1) < x^2 := by
      nlinarith [mul_pos (show 0 < r+1-c by linarith) (show 0 < r-1 by linarith)]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right m
      (add_nonneg (sq_nonneg (c+x)) (sq_nonneg (c-x))))
    unfold mass
    rw [max_eq_left (by linarith : 0 ≤ c-1+r), max_eq_right (le_of_not_ge pos)]
    linarith [mul_lt_mul_of_pos_left q hc]
