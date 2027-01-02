import OMAStatements.S_arxiv_2301_08681_c2
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

open OMA.S_arxiv_2301_08681_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_08681_c2.main := by
  intro J _ _ A B
  have hd : deformation A B ↔ B ⊆ A := by
    constructor
    · intro h
      exact h (· ⊆ A) (Finset.Subset.refl _) (fun U i _ hu =>
        Finset.Subset.trans (Finset.erase_subset i U) hu)
    · intro sub P base step
      have remove (s : Finset J) : P (A \ s) := by
        induction s using Finset.induction_on with
        | empty => simpa using base
        | @insert i t _ ih =>
          have e : A \ insert i t = (A \ t).erase i := by
            ext j
            simp [and_left_comm]
          rw [e]
          by_cases hi : i ∈ A \ t
          · exact step _ _ hi ih
          · simpa [Finset.erase_eq_of_notMem hi] using ih
      simpa [Finset.sdiff_sdiff_eq_self sub] using remove (A \ B)
  have hs : summands A B ↔ B ⊆ A := by
    constructor
    · intro h i hi
      exact (h i none (Or.inr hi)).resolve_left (by simp)
    · intro h i j hj
      exact Or.imp_right (fun k => h k) hj
  rw [hd, hs]
  refine ⟨Iff.rfl, ?_⟩
  constructor
  · intro h m
    funext i
    by_cases hi : i ∈ B
    · simp [factors, hi, h hi]
    · by_cases hj : i ∈ A <;> simp [factors, hi, hj]
  · intro h i hi
    by_contra hn
    have e := congrFun (h (fun _ => (0, 0, 1))) i
    simp [factors, hi, hn] at e
