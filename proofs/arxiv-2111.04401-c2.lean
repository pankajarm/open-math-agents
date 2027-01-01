import OMAStatements.S_arxiv_2111_04401_c2
import Mathlib

namespace WF02BSpline
open OMA.S_arxiv_2111_04401_c2
lemma tp_of_le {x : ℝ} (h : x ≤ 0) : tp x = 0 := by simp [tp, max_eq_right h]
lemma tp_of_ge {x : ℝ} (h : 0 ≤ x) : tp x = x ^ 2 := by simp [tp, max_eq_left h]
lemma tp_deriv (x : ℝ) : HasDerivAt tp (2 * max x 0) x := by
  have hc : Continuous (fun y : ℝ => 2 * max y 0) := by fun_prop
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (f := tp) ?_ (by unfold tp; fun_prop) hc.continuousAt x
  intro y hy
  rcases lt_or_gt_of_ne hy with h | h
  · have : tp =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with z hz using tp_of_le (le_of_lt hz)
    rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq this
  · have : tp =ᶠ[nhds y] fun z => z ^ 2 := by
      filter_upwards [Ioi_mem_nhds h] with z hz using tp_of_ge (le_of_lt hz)
    rw [max_eq_left h.le]
    have := (hasDerivAt_pow 2 y).congr_of_eventuallyEq this
    simpa [mul_comm] using this
end WF02BSpline

open OMA.S_arxiv_2111_04401_c2 WF02BSpline in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_04401_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd : ∀ x, HasDerivAt bspline ((2 * max x 0 - 3 * (2 * max (x - 1) 0) + 3 * (2 * max (x - 2) 0)
        - 2 * max (x - 3) 0) / 2) x := by
      intro x
      have h1 := tp_deriv x
      have h2 := (tp_deriv (x - 1)).comp x ((hasDerivAt_id x).sub_const 1)
      have h3 := (tp_deriv (x - 2)).comp x ((hasDerivAt_id x).sub_const 2)
      have h4 := (tp_deriv (x - 3)).comp x ((hasDerivAt_id x).sub_const 3)
      have := (((h1.sub (h2.const_mul 3)).add (h3.const_mul 3)).sub h4).div_const 2
      refine HasDerivAt.congr_deriv (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)) ?_
      · simp [bspline, Function.comp_def]
      · ring
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (hd x).differentiableAt, ?_⟩
    have : deriv bspline = fun x => (2 * max x 0 - 3 * (2 * max (x - 1) 0) + 3 * (2 * max (x - 2) 0)
        - 2 * max (x - 3) 0) / 2 := funext fun x => (hd x).deriv
    rw [this]; fun_prop
  · intro x
    unfold bspline
    rcases le_total x 0 with h0 | h0
    · rw [tp_of_le h0, tp_of_le (by linarith), tp_of_le (by linarith), tp_of_le (by linarith)]; norm_num
    rcases le_total x 1 with h1 | h1
    · rw [tp_of_ge h0, tp_of_le (by linarith), tp_of_le (by linarith), tp_of_le (by linarith)]; nlinarith
    rcases le_total x 2 with h2 | h2
    · rw [tp_of_ge h0, tp_of_ge (by linarith), tp_of_le (by linarith), tp_of_le (by linarith)]; nlinarith
    rcases le_total x 3 with h3 | h3
    · rw [tp_of_ge h0, tp_of_ge (by linarith), tp_of_ge (by linarith), tp_of_le (by linarith)]; nlinarith
    · rw [tp_of_ge h0, tp_of_ge (by linarith), tp_of_ge (by linarith), tp_of_ge (by linarith)]; nlinarith
  · intro x hx
    unfold bspline
    rcases hx with h | h
    · rw [tp_of_le h, tp_of_le (by linarith), tp_of_le (by linarith), tp_of_le (by linarith)]; norm_num
    · rw [tp_of_ge (by linarith), tp_of_ge (by linarith), tp_of_ge (by linarith), tp_of_ge (by linarith)]
      ring
  · intro x h0 h1
    unfold bspline
    rw [tp_of_ge h0, tp_of_le (show x - 1 ≤ 0 by linarith), tp_of_le (show x - 2 ≤ 0 by linarith),
      tp_of_le (show x - 3 ≤ 0 by linarith), tp_of_ge (show 0 ≤ x + 1 by linarith),
      tp_of_ge (show 0 ≤ x + 1 - 1 by linarith), tp_of_le (show x + 1 - 2 ≤ 0 by linarith),
      tp_of_le (show x + 1 - 3 ≤ 0 by linarith), tp_of_ge (show 0 ≤ x + 2 by linarith),
      tp_of_ge (show 0 ≤ x + 2 - 1 by linarith), tp_of_ge (show 0 ≤ x + 2 - 2 by linarith),
      tp_of_le (show x + 2 - 3 ≤ 0 by linarith)]
    ring
