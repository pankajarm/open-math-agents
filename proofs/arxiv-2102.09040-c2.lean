import OMAStatements.S_arxiv_2102_09040_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2102_09040_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_09040_c2.main := by
  intro X inst h A B d hh sub hd f s p hf hs hp
  have estimate : ∀ ε : ℝ, 0 < ε →
      -2*ε < s-p ∧ s-p < d+3*ε ∧ ((∀ x, f x = 1) → d-3*ε < s-p) := by
    intro ε he
    obtain ⟨a, ha⟩ := hs ε he
    obtain ⟨b, hb⟩ := hp ε he
    obtain ⟨c, hc⟩ := hd ε he
    let n := a+b+c
    obtain ⟨al, au⟩ := ha n (by unfold n; omega)
    obtain ⟨bl, bu⟩ := hb n (by unfold n; omega)
    obtain ⟨cl, cu⟩ := hc n (by unfold n; omega)
    let E := A n \ B n
    have eq : mass h A f n = h n * (∑ i ∈ E, f i) + mass h B f n := by
      unfold mass E
      rw [← mul_add, Finset.sum_sdiff (sub n)]
    have cst : (∑ _i ∈ E, (1:ℝ)) = E.card := by simp
    change d-ε < h n * (E.card : ℝ) at cl
    change h n * (E.card : ℝ) < d+ε at cu
    have lo := mul_nonneg (hh n) (Finset.sum_nonneg (s := E) (fun i _ => (hf i).1))
    have hi := mul_le_mul_of_nonneg_left
      (show ∑ i ∈ E, f i ≤ (E.card : ℝ) by
        rw [← cst]
        exact Finset.sum_le_sum fun i _ => (hf i).2) (hh n)
    refine ⟨by linarith, by linarith, ?_⟩
    intro one
    have ident : (∑ i ∈ E, f i) = (E.card : ℝ) := by simp [one]
    rw [ident] at eq
    linarith
  have upper : s-p ≤ d := by
    by_contra! gt
    linarith [(estimate ((s-p-d)/4) (by linarith)).2.1]
  refine ⟨?_, upper, ?_⟩
  · by_contra! neg
    linarith [(estimate ((p-s)/3) (by linarith)).1]
  · intro one
    apply le_antisymm upper
    by_contra! lt
    linarith [(estimate ((d-(s-p))/4) (by linarith)).2.2 one]
