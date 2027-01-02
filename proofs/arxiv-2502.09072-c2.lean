import OMAStatements.S_arxiv_2502_09072_c2
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2502_09072_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_09072_c2.main := by
  intro K T _ S tabs q t D w theta rule
  let p := fun C : Finset Nat => ∏ i ∈ C, (t i - 1)
  have expand (C) (hc : C ∈ S.powerset) :
      (q-1) * (p C * (q-1)^(S.card - C.card) * theta C) =
        ∑ u ∈ tabs, if Disjoint C (D u) then p C * w u else 0 := by
    calc
      _ = p C * ((q-1)^(S.card - C.card + 1) * theta C) := by
        rw [pow_succ]
        ring
      _ = _ := by
        rw [rule C hc, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        split <;> simp
  rw [Finset.mul_sum, Finset.sum_congr rfl expand, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  have allowed : S.powerset.filter (fun C => Disjoint C (D u)) =
      (S \ D u).powerset := by
    apply Finset.ext
    intro C
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset, Finset.subset_sdiff]
  rw [← Finset.sum_filter, allowed, ← Finset.sum_mul]
  congr 1
  have e := Finset.prod_add_one (f := fun i => t i - 1) (S \ D u)
  simpa only [p, sub_add_cancel] using e.symm
