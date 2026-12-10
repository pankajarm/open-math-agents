import OMAStatements.S_oeis_a340493
import Mathlib

namespace OMA.W290

open OMA.S_oeis_a340493 in
theorem pc_mono (n : ℕ) : partitionCount n ≤ partitionCount (n + 1) := by
  unfold partitionCount
  let f : Nat.Partition n → Nat.Partition (n + 1) := fun p =>
    { parts := 1 ::ₘ p.parts
      parts_pos := by
        intro i hi
        rcases Multiset.mem_cons.mp hi with h | h
        · omega
        · exact p.parts_pos h
      parts_sum := by simp [p.parts_sum]; omega }
  apply Fintype.card_le_of_injective f
  intro a b h
  have : 1 ::ₘ a.parts = 1 ::ₘ b.parts := congrArg Nat.Partition.parts h
  exact Nat.Partition.ext (Multiset.cons_inj_right 1 |>.mp this)

end OMA.W290

open OMA.S_oeis_a340493 in
theorem OMA.solution : type_of% @OMA.S_oeis_a340493.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp := OMA.W290.pc_mono m
  have hc : columnCount m ≤ columnCount (m + 1) := by
    unfold columnCount
    rw [Finset.sum_range_succ]; omega
  have hsub : table m ⊆ table (m + 1) := by
    unfold table
    exact Finset.product_subset_product (Finset.range_subset_range.mpr hp)
      (Finset.range_subset_range.mpr hc)
  unfold sectionCells OMA.S_oeis_a340493.sequence cumulative
  simp only [Nat.add_sub_cancel]
  rw [Finset.card_sdiff_of_subset hsub]
  simp [table, Finset.card_product]
