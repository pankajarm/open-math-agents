import OMAStatements.S_mo_316672_c2
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open OMA.S_mo_316672_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_316672_c2.main := by
  intro n hn V C _ _ w a g pull c hi hc hw hg ha
  have hw' (S : Finset (Fin n)) : w S = ∑ i ∈ S, g i := by
    induction S using Finset.induction_on with
    | empty => simpa using hw
    | @insert i S h ih => rw [hg i S h, ih, sum_insert h]
  let b (T : Finset (Fin n)) := ∑ i : Fin n, if T = {i} then g i else 0
  have hb (S : Finset (Fin n)) : (∑ T ∈ S.powerset, b T) = w S := by
    rw [hw']
    unfold b
    rw [sum_comm]
    simp [Finset.sum_ite_eq']
  have hu (S : Finset (Fin n)) : a S = b S := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      have h := (ha S).symm.trans (hb S).symm
      have hs := mem_powerset_self S
      rw [← add_sum_erase _ a hs, ← add_sum_erase _ b hs] at h
      have he : (∑ T ∈ S.powerset.erase S, a T) =
          ∑ T ∈ S.powerset.erase S, b T := by
        apply sum_congr rfl
        intro T hT
        obtain ⟨hne,hT⟩ := mem_erase.mp hT
        exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hT,hne⟩)
      rw [he] at h
      exact add_right_cancel h
  have hv (S : Finset (Fin n)) (hs : S.card ≠ 1) : a S = 0 := by
    rw [hu]
    apply sum_eq_zero
    intro i _
    have h : S ≠ {i} := by intro he; rw [he] at hs; exact hs (card_singleton i)
    simp [h]
  refine ⟨?_,hv,hi ?_⟩
  · intro i
    rw [hu]
    simp [b, Finset.sum_ite_eq]
  · rw [hc,map_zero]
    apply hv
    simp
    omega
