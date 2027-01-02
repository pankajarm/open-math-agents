import OMAStatements.S_arxiv_2304_11368_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2304_11368_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_11368_c2.main := by
  intro I inst Q b V u w v r a c pos hw hv sub res iw hr
  let e := w-v
  have coerc : energy Q e = ∑ i, Q i * dot (r i) (e i) := by
    simpa [energy, conv, e] using res (w-v) (sub w hw v hv)
  have nn : ∀ x : Sample, 0 ≤ dot x x := by
    intro x
    unfold dot
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have y : 2 * (∑ i, Q i * dot (r i) (e i)) ≤ energy Q r + energy Q e := by
    unfold energy
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have t := mul_nonneg (pos i) (nn (r i - e i))
    simp only [dot, Prod.fst_sub, Prod.snd_sub] at t ⊢
    linarith
  have bound : energy Q e ≤ c^2 := by linarith
  refine ⟨bound, ?_⟩
  have y' : energy Q (u-v) ≤ 2*(energy Q (u-w) + energy Q e) := by
    unfold energy
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have t := mul_nonneg (pos i) (nn ((u-w) i - e i))
    simp only [e, dot, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub] at t ⊢
    linarith
  linarith
