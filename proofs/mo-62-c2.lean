import OMAStatements.S_mo_62_c2
import Mathlib

namespace W13mo62

lemma closed_of_lc {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (hH : IsLocallyClosed (H : Set G)) : IsClosed (H : Set G) := by
  obtain ⟨U, Z, hU, hZ, hs⟩ := hH
  have hHU : (H : Set G) ⊆ U := hs ▸ Set.inter_subset_left
  have hclZ : closure (H : Set G) ⊆ Z := closure_minimal (hs ▸ Set.inter_subset_right) hZ
  rw [← closure_subset_iff_isClosed]
  intro g hg
  have hN : IsOpen {x : G | x⁻¹ * g ∈ U} := hU.preimage (by fun_prop)
  have hgN : g ∈ {x : G | x⁻¹ * g ∈ U} := by
    simp only [Set.mem_ofPred_eq, inv_mul_cancel]
    exact hHU H.one_mem
  obtain ⟨h, hhN, hhH⟩ := mem_closure_iff.mp hg _ hN hgN
  have hK : h⁻¹ * g ∈ closure (H : Set G) := by
    rw [← Subgroup.topologicalClosure_coe] at hg ⊢
    exact H.topologicalClosure.mul_mem
      (H.topologicalClosure.inv_mem (H.le_topologicalClosure hhH)) hg
  have hmem : h⁻¹ * g ∈ (H : Set G) := by
    rw [hs]; exact ⟨hhN, hclZ hK⟩
  have : g = h * (h⁻¹ * g) := by group
  rw [this]
  exact H.mul_mem hhH hmem

end W13mo62

theorem OMA.solution : type_of% @OMA.S_mo_62_c2.main := by
  intro k₀ K _ _ _ _ H hH
  have hc := W13mo62.closed_of_lc H hH
  have hfix : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hc⟩
  refine ⟨hc, hfix, IntermediateField.fixedField H, hfix, fun L hL => ?_⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, hL]
