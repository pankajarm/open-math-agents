import OMAStatements.S_mo_361197
import Mathlib

open OMA.S_mo_361197 in
theorem OMA.solution : type_of% @OMA.S_mo_361197.main := by
  intro L R _ _ E w p q
  have key : ∀ M : L ≃ R,
      cost (reduced w p q) M = cost w M - (∑ l, p l) - (∑ r, q r) := by
    intro M
    simp only [cost, reduced, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp M q]
  refine ⟨key, fun hnn ⟨M₀, hM₀E, hM₀⟩ M hME => ?_⟩
  have h0 : cost (reduced w p q) M₀ = 0 := by simp [cost, hM₀]
  have hnnM : ∀ N : L ≃ R, allowed E N → 0 ≤ cost (reduced w p q) N :=
    fun N hN => Finset.sum_nonneg (fun l _ => hnn l (N l) (hN l))
  constructor
  · intro hopt
    have h1 := hopt M₀ hM₀E
    have h2 := key M
    have h3 := key M₀
    have hle : cost (reduced w p q) M ≤ 0 := by linarith
    have hz : cost (reduced w p q) M = 0 := le_antisymm hle (hnnM M hME)
    intro l
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hnn l (M l) (hME l))).mp hz l
      (Finset.mem_univ _)
  · intro hz N hN
    have e1 : cost (reduced w p q) M = 0 := by simp [cost, hz]
    have e2 := hnnM N hN
    have e3 := key M
    have e4 := key N
    linarith
