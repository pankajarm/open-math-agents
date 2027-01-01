import OMAStatements.S_oeis_a182879_c2
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open OMA.S_oeis_a182879_c2

open Finset

private theorem describe (n k : Nat) (hk : k ≤ n) :
    paths n k = powersetCard (n-k) (range k) ×ˢ powersetCard (n-k) (range k) := by
  ext ⟨A,B⟩
  simp only [paths, mem_filter, mem_product, mem_powerset, mem_powersetCard]
  constructor
  · rintro ⟨⟨hA,hB⟩,ha,hb⟩
    exact ⟨⟨hA,by omega⟩, ⟨hB,by omega⟩⟩
  · rintro ⟨⟨hA,ha⟩,⟨hB,hb⟩⟩
    exact ⟨⟨hA,hB⟩,by omega,by omega⟩

private theorem countPaths (n k : Nat) (hk : k ≤ n) :
    (paths n k).card = (Nat.choose k (n-k))^2 := by
  rw [describe n k hk, card_product, card_powersetCard, card_range, Nat.pow_two]

theorem OMA.solution : type_of% @OMA.S_oeis_a182879_c2.main := by
  refine ⟨countPaths, ?_⟩
  intro n
  unfold totalLength
  apply sum_congr rfl
  intro k hk
  rw [countPaths n k (Nat.le_of_lt_succ (mem_range.mp hk))]
