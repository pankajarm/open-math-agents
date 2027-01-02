import OMAStatements.S_arxiv_2004_14497_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2004_14497_c2

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2004_14497_c2.main := by
  intro n e d he hE hd hD
  refine ⟨?_, ?_, ?_⟩
  · have pos := mul_pos he hd
    have upper := mul_le_mul hE hD hd.le (show (0:ℝ) ≤ 1/8 by norm_num)
    intro s
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases s <;> simp [propScore] <;> linarith
    · cases s <;> simp [propScore] <;> linarith
    · simp [mean]
      ring
    · intro a
      cases s <;> cases a <;> simp [mean] <;> constructor <;> linarith
  · have law (z : Bool × Bool) : (cell e d true z + cell e d false z)/2 = 1/4 := by
      obtain ⟨a,y⟩ := z
      cases a <;> cases y <;> simp [cell, propScore, mean, prob] <;> ring
    intro z
    simp [law]
  · intro T
    have point (z : Obs n) :
        8*e^2*d^2 ≤ (T z - 0)^2 + (T z - -4*e*d)^2 := by
      nlinarith [sq_nonneg (T z + 2*e*d)]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun z _ => point z)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    have hn : 0 < (Fintype.card (Obs n) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    unfold loss
    rw [le_div_iff₀ hn, le_div_iff₀ hn]
    by_cases hx : 4*e^2*d^2*(Fintype.card (Obs n) : ℝ) ≤ ∑ z, (T z - 0)^2
    · exact Or.inl hx
    · exact Or.inr (by linarith)
