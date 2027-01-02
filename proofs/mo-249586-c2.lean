import OMAStatements.S_mo_249586_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_249586_c2

theorem OMA.solution : type_of% @OMA.S_mo_249586_c2.main := by
  intro a b c t ha ht hdet
  have ht0 : 0 < t := by linarith
  have hab : t*(a/t) = a := mul_div_cancel₀ a ht0.ne'
  have hcb : t*(c/t) = c := mul_div_cancel₀ c ht0.ne'
  have htr : 2*a < twistedTrace a t := by
    apply lt_of_mul_lt_mul_left _ ht0.le
    unfold twistedTrace
    have h := mul_pos (show 0 < a by linarith) (pow_pos (show 0 < t-1 by linarith) 2)
    linarith
  refine ⟨?_, htr, ?_⟩
  · calc
      _ = a*(t*(a/t)) - b*(t*(c/t)) := by ring
      _ = 1 := by rw [hab, hcb, ← pow_two, hdet]
  intro q r hq hq1 hr hr1 h0 h1
  have hqr : 0 < 1 - q*r := by
    have := mul_lt_mul_of_pos_left hr1 hq
    linarith
  have hlt : r < q := by
    have hi := mul_lt_mul_of_pos_right htr (mul_pos hq hr)
    have he := congrArg (fun x : ℝ => x*r) h0
    have hf := congrArg (fun x : ℝ => x*q) h1
    apply lt_of_mul_lt_mul_right _ hqr.le
    linarith only [hi, he, hf]
  refine ⟨hlt, ?_⟩
  intro m hm
  exact sub_lt_sub_left (pow_lt_pow_left₀ hlt hr.le (by omega : 2*m ≠ 0)) 1
