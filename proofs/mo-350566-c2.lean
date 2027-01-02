import OMAStatements.S_mo_350566_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic

open OMA.S_mo_350566_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_350566_c2.main := by
  intro I inst dec w N u a b c d nod wu wa wb wc wd nonneg sym unit dim one
  simp at nod
  obtain ⟨⟨hua,hub,huc,hud⟩,⟨hab,hac,had⟩,⟨hbc,hbd⟩,hcd⟩ := nod
  have bound : (N b c : ℝ) * w c ≤ ∑ j, (N b j : ℝ) * w j :=
    Finset.single_le_sum (f := fun j => (N b j : ℝ) * w j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (nonneg j)) (mem_univ c)
  rw [wc, dim, wb] at bound
  have hm : N b c * 7 ≤ 5*5 := by exact_mod_cast bound
  by_contra h
  have he : (∑ j ∈ ({u,a,b,c,d} : Finset I), (N c j : ℝ) * w j) = 5 * w c := by
    rw [← dim]
    apply Finset.sum_subset (subset_univ _)
    intro j _ hj
    have hz : N c j = 0 := Nat.eq_zero_of_not_pos (fun pos => h ⟨j,hj,pos⟩)
    rw [hz, Nat.cast_zero, zero_mul]
  have hu : N c u = 0 := by rw [sym, unit, if_neg (Ne.symm hac)]
  have ha : N c a = 1 := (sym c a).trans one
  have hb := sym c b
  simp [hua,hub,huc,hud,hab,hac,had,hbc,hbd,hcd,hu,ha,hb,wa,wb,wc,wd] at he
  have eq : 5 + (N b c * 5 + (N c c * 7 + N c d * 7)) = 5*7 := by
    exact_mod_cast he
  omega
