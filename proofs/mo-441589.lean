import OMAStatements.S_mo_441589
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_441589 in
theorem OMA.solution : type_of% @OMA.S_mo_441589.main := by
  intro μ i j hij
  have hr : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hij
  have hc : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hij
  have ha1 : armLen μ.transpose (j, i) = legLen μ (i, j) := by
    simp [armLen, legLen, YoungDiagram.rowLen_transpose]
  have ha2 : legLen μ.transpose (j, i) = armLen μ (i, j) := by
    simp [armLen, legLen, YoungDiagram.colLen_transpose]
  refine ⟨ha1, ha2, ?_, ?_, ?_⟩
  · simp only [hookLen, ha1, ha2]; omega
  · simp [hookLen]
  · let S1 : Finset (ℕ × ℕ) := {i} ×ˢ Finset.Ico j (μ.rowLen i)
    let S2 : Finset (ℕ × ℕ) := Finset.Ico (i + 1) (μ.colLen j) ×ˢ {j}
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [S1, S2, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at h1 h2
      omega
    have hsub : S1 ∪ S2 ⊆ μ.cells := by
      rintro ⟨x, y⟩ h
      rw [YoungDiagram.mem_cells]
      simp only [S1, S2, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_Ico] at h
      rcases h with ⟨rfl, h1, h2⟩ | ⟨⟨h1, h2⟩, rfl⟩
      · exact YoungDiagram.mem_iff_lt_rowLen.mpr h2
      · exact YoungDiagram.mem_iff_lt_colLen.mpr h2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    simp only [S1, S2, Finset.card_product, Finset.card_singleton, Nat.card_Ico] at hcard
    simp only [hookLen, armLen, legLen]
    show _ ≤ μ.cells.card
    omega
