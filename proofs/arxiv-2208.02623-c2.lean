import OMAStatements.S_arxiv_2208_02623_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_2208_02623_c2

private theorem secant {I : Type} [Fintype I] (x L C : I → ℝ)
    (hx : ∀ i, 0 < x i) (a b c : ℝ) (hab : a < b) (hbc : b < c)
    (hc : ∀ i, c < L i) :
    (c-b) * (err x L C b - err x L C a) ≤
      (b-a) * (err x L C c - err x L C b) := by
  unfold err
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h1 := sub_pos.mpr (hc i)
  have h2 := sub_pos.mpr (hbc.trans (hc i))
  have h3 := sub_pos.mpr (hab.trans (hbc.trans (hc i)))
  have h4 := sub_pos.mpr hab
  have h5 := sub_pos.mpr hbc
  have h6 := sub_pos.mpr (hab.trans hbc)
  have h7 := hx i
  apply sub_nonneg.mp
  calc
    0 ≤ x i*(b-a)*(c-b)*(c-a)/((L i-a)*(L i-b)*(L i-c)) := by positivity
    _ = _ := by field_simp; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_02623_c2.main := by
  intro I _ _ x L C D hx hL N ha hb hb' hc hd
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos (α := I))
  have low := secant x L C hx 1.0800 1.0825 1.08366 (by norm_num)
    (by norm_num) (fun i => lt_trans (by norm_num) (hL i))
  have high := secant x L C hx 1.0825 1.08366 1.0850 (by norm_num) (by norm_num) hL
  have eq : (∑ i, (D i - C i)) = err x L C 1.08366 - err x L D 1.08366 := by
    unfold err
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [eq, hd]
  constructor <;> linarith
