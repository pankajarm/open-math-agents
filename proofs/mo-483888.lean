import OMAStatements.S_mo_483888
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_483888.main := by
  intro G _ _ g hg
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  have : IsCoatomic (Subgroup G) := Finite.to_isCoatomic
  rcases IsCoatomic.eq_top_or_exists_le_coatom (Subgroup.centralizer ({g} : Set G)) with h | h
  · exfalso
    apply hg
    rw [Subgroup.mem_center_iff]
    intro x
    have hx : x ∈ Subgroup.centralizer ({g} : Set G) := by rw [h]; trivial
    rw [Subgroup.mem_centralizer_iff] at hx
    exact (hx g rfl).symm
  · obtain ⟨M, hM, hle⟩ := h
    exact ⟨M, hM, hle⟩
