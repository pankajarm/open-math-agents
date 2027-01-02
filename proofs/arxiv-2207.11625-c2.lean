import OMAStatements.S_arxiv_2207_11625_c2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range

open OMA.S_arxiv_2207_11625_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11625_c2.main := by
  intro X Y _ _ S n D k box tag trace bound sep
  have size : S.card = n := by
    clear bound sep
    induction trace with
    | start => rfl
    | fresh _ hx ih => rw [card_insert_of_notMem hx, ih]
    | push _ hy hx ih =>
      rw [card_insert_of_notMem hx, card_erase_of_mem hy]
      have hp := card_pos.mpr ⟨_,hy⟩
      omega
  have enc : S.card ≤ ((S.image box) ×ˢ (range k)).card := by
    refine card_le_card_of_injOn (fun x => (box x, tag x)) ?_ ?_
    · intro x hx
      exact mem_product.mpr ⟨mem_image_of_mem box hx,mem_range.mpr (bound x hx)⟩
    · intro x hx y hy h
      exact sep x hx y hy (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [size, card_product, card_range] at enc
  refine ⟨size, enc, fun h => ?_⟩
  apply Nat.lt_of_not_ge
  intro hn
  have hs := Nat.pow_le_pow_left enc 2
  rw [Nat.mul_pow] at hs
  exact Nat.not_le_of_gt h (hs.trans (Nat.mul_le_mul_right _ hn))
