import OMAStatements.S_arxiv_2502_13771_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2502_13771_c2

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_13771_c2.main := by
  intro A B h z e hh he ea eb eq step hz za zb n
  induction n with
  | zero => simpa [trajectory] using And.intro hz (And.intro za zb)
  | succ n ih =>
    let t := trajectory A B h z n
    let u := trajectory A B h z (n+1)
    obtain ⟨ht, ta, tb, err⟩ := ih
    change 0 ≤ t at ht
    change t ≤ A at ta
    change t ≤ B at tb
    change |t-e| ≤ _ at err
    let p := (A-t)*(B-t)
    let s := 1+A+B-t-e
    have ha := sub_nonneg.mpr ta
    have hb := sub_nonneg.mpr tb
    have ss : 1 ≤ s := by unfold s; linarith
    have pe : e ≤ t+p := by
      rcases le_total e t with le|le
      · exact le.trans (le_add_of_nonneg_right (mul_nonneg ha hb))
      · have prod : (A-e)*(B-e) ≤ p := mul_le_mul (by linarith) (by linarith)
          (by linarith) ha
        linarith
    have pu : t+p ≤ A+A*B :=
      add_le_add ta (mul_le_mul (by linarith) (by linarith) hb (by linarith))
    let r := 1-2*h*s*(t+p)
    have h2 : 0 ≤ 2*h := by linarith
    have rs : 2*h ≤ 2*h*s := by simpa using mul_le_mul_of_nonneg_left ss h2
    have rl : 0 ≤ r := by
      unfold r
      apply sub_nonneg.mpr
      apply le_trans _ step
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by unfold s; linarith) h2) pu
        (by linarith) (mul_nonneg h2 (by linarith))
    have ru : r ≤ 1-2*h*e := by
      unfold r
      exact sub_le_sub_left (mul_le_mul rs pe he.le (h2.trans rs)) _
    have r1 : r ≤ 1 := by linarith [mul_nonneg h2 he.le]
    have factor : u-e = r*(t-e) := by
      have f : p-t = -s*(t-e) := by
        unfold p s
        linarith
      have euler : u = t + 2*h*((A-t)^2*(B-t)^2-t^2) := by
        unfold u t
        rw [trajectory]
      rw [euler]
      calc
        _ = (t-e) + 2*h*(p-t)*(t+p) := by unfold p; ring
        _ = _ := by rw [f]; unfold r; ring
    change 0 ≤ u ∧ u ≤ A ∧ u ≤ B ∧ |u-e| ≤ _
    have up (x : ℝ) (a : t ≤ x) (b : e ≤ x) : u ≤ x := by
      linarith [mul_le_mul_of_nonneg_left a rl,
        mul_le_mul_of_nonneg_left b (sub_nonneg.mpr r1)]
    refine ⟨?_, up A ta ea, up B tb eb, ?_⟩
    · linarith [mul_nonneg rl ht, mul_nonneg (sub_nonneg.mpr r1) he.le]
    · rw [factor, abs_mul, abs_of_nonneg rl, pow_succ', mul_assoc]
      exact mul_le_mul ru err (abs_nonneg _) (rl.trans ru)
