import OMAStatements.S_mo_392144_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

open OMA.S_mo_392144_c2

theorem OMA.solution : type_of% @OMA.S_mo_392144_c2.main := by
  intro x h hg L hl hmul t ht u v
  have hx : 0 < x := lt_trans zero_lt_one h
  have logPower (n : ℕ) : L (t*x^n) = L t + (n:ℝ)*L x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, hmul _ x (mul_pos ht (pow_pos hx n)) hx,
        ih, Nat.cast_succ]
      ring
  have hu : radius L u = 50*(L x)^2 := by
    simp only [u, radius, logPower]
    norm_num
    ring
  have hv : radius L v = 32*(L x)^2 := by
    simp only [v, radius, logPower]
    norm_num
    ring
  refine ⟨?_, ?_, hu, hv, ?_⟩
  · simp only [frobSq,u,v]
    linear_combination -t * (x-1)^2 * (x^2+x+1) * hg
  · simp only [detSq,u,v]
    ring
  · rw [hu,hv]
    linarith [sq_pos_of_ne_zero hl]
