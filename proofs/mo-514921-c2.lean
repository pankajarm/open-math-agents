import OMAStatements.S_mo_514921_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_514921_c2

theorem OMA.solution : type_of% @OMA.S_mo_514921_c2.main := by
  intro Ω s σ a b d w perm swap
  have sym (A B : Plan) (D : Deck) (h k : Hist) :
      score B A k h (D.map Prod.swap) = -score A B h k D := by
    induction D generalizing h k with
    | nil => simp [score]
    | cons p ds ih =>
      obtain ⟨x,y⟩ := p
      simp only [List.map_cons,Prod.swap_prod_mk,score,ih]
      omega
  have neg (z : ℤ) : payoff (-z) = - payoff z := by
    unfold payoff
    split_ifs <;> first | omega | norm_num
  let t := fun i => w i * payoff (score (a i) (b i) [] [] (d i))
  have c : (∑ i ∈ s, t i) = ∑ i ∈ s, -t i := by
    apply Finset.sum_equiv σ perm
    intro i hi
    obtain ⟨ha,hb,hd,hw⟩ := swap i hi
    dsimp only [t]
    rw [ha,hb,hd,hw,sym (a i) (b i),neg,mul_neg,neg_neg]
  rw [Finset.sum_neg_distrib] at c
  change ∑ i ∈ s, t i = 0
  linarith
