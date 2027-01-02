import OMAStatements.S_arxiv_2104_09401_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2104_09401_c2

private theorem evalBridge {I : Integral} (h : Cubic I) (a b : ℝ) :
    bridge I a b = (b-a)^2 * ((a+b)/2*(1-(a+b)/2) - (b-a)/6) := by
  have inner (v : ℝ) : I a v (fun u => u*(1-v)) =
      -(a^2)/2 + (a^2/2)*v + (1/2)*v^2 + (-1/2)*v^3 := by
    rw [show (fun u : ℝ => u*(1-v)) =
        (fun u : ℝ => 0+(1-v)*u+0*u^2+0*u^3) by funext u; ring]
    rw [h]
    ring
  unfold bridge
  simp_rw [inner]
  rw [h]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_09401_c2.main := by
  intro I h a b ha hab hb hw
  have gap : bridge I 0 1 - bridge I a b =
      (1-(b-a))^2*(1+2*(b-a))/12 + (b-a)^2*((a+b)/2-1/2)^2 := by
    rw [evalBridge h, evalBridge h]
    ring
  refine ⟨gap, ?_⟩
  intro J _ s t hs ht
  have lt : bridge I a b < bridge I 0 1 := by
    apply sub_pos.mp
    rw [gap]
    have h1 : 0 < 1-(b-a) := by linarith
    have h2 : 0 < b-a := by linarith
    positivity
  apply Finset.sum_lt_sum
  · intro i _
    exact mul_le_mul_of_nonneg_left lt.le (mul_nonneg (sq_nonneg _) (hs i).le)
  · obtain ⟨i, hi⟩ := ht
    exact ⟨i, Finset.mem_univ i,
      mul_lt_mul_of_pos_left lt (mul_pos (sq_pos_of_ne_zero hi) (hs i))⟩
