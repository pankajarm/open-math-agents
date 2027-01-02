import OMAStatements.S_arxiv_2608_14410_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card

open OMA.S_arxiv_2608_14410_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_14410_c2.main := by
  intro n s j p m I u v a h k nk reg det turns col signed h0 h1 special seed prop
  have ordinary (x y : ℕ) (lo : 4 ≤ y) (hi : y ≤ 2*x) : I x y := by
    induction x generalizing y with
    | zero => omega
    | succ x ih =>
      by_cases small : x < 2
      · have x1 : x = 1 := by omega
        have y4 : y = 4 := by omega
        subst x y
        exact seed
      by_cases mid : y ≤ 2*x
      · exact (prop x y mid (ih y lo mid)).1
      have edge : I x (2*x) := ih _ (by omega) le_rfl
      obtain ⟨_, h, g⟩ := prop x _ le_rfl edge
      rcases show y = 2*x+1 ∨ y = 2*x+2 by omega with e|e
      · rw [e]
        exact h
      · rw [e]
        exact g
  have nonzero (i : Fin n) : detR (u i) (v i) ≠ 0 := by
    rw [det]
    exact mul_ne_zero (mul_ne_zero nk (reg i).1) (pow_ne_zero _ (reg i).2)
  have eq : s = n := by
    rw [turns, filter_true_of_mem (fun i _ => nonzero i)]
    exact card_univ.trans (Fintype.card_fin _)
  have small : j < 4 := by
    by_contra e
    exact special (ordinary s j (by omega) signed)
  refine ⟨ordinary,eq,?_,?_,?_⟩ <;> omega
