import OMAStatements.S_mo_324934
import Mathlib
-- Credit: @pankajarm

namespace OMA.X202W4G
open OMA.S_mo_324934

theorem countable_sigma {P : Type} [TopologicalSpace P] (A : Set P) (hA : A.Countable) :
    OMA.S_mo_324934.IsSigmaCompact A := by
  rcases A.eq_empty_or_nonempty with h | h
  · exact ⟨fun _ => ∅, fun _ => isCompact_empty, by simp [h]⟩
  · obtain ⟨g, rfl⟩ := hA.exists_eq_range h
    refine ⟨fun n => {g n}, fun _ => isCompact_singleton, ?_⟩
    ext y; simp

end OMA.X202W4G

open OMA.S_mo_324934 OMA.X202W4G in
theorem OMA.solution : type_of% @OMA.S_mo_324934.main := by
  intro X
  refine ⟨?_, ?_, ?_⟩
  · intro hX P _ _ f _ hinj A hA
    have hpre : (f ⁻¹' X).Countable := hX.preimage hinj
    exact ⟨A, countable_sigma A (hpre.mono hA), Set.inter_eq_left.mpr hA⟩
  · intro hU P hP A hA
    exact hU P Subtype.val continuous_subtype_val Subtype.val_injective A hA
  · intro hS A hA
    have hP : PolishSpace (Set.univ : Set ℝ) := isClosed_univ.polishSpace
    obtain ⟨C', ⟨K, hK, hCK⟩, hC'⟩ := hS Set.univ hP (Subtype.val ⁻¹' A)
      (fun p hp => hA hp)
    refine ⟨Subtype.val '' C', ⟨fun n => Subtype.val '' K n,
      fun n => (hK n).image continuous_subtype_val, by rw [hCK, Set.image_iUnion]⟩, ?_⟩
    ext y
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hy⟩
      have : p ∈ C' ∩ (Subtype.val ⁻¹' X : Set (Set.univ : Set ℝ)) := ⟨hp, hy⟩
      rw [hC'] at this
      exact this
    · intro hy
      have : (⟨y, trivial⟩ : (Set.univ : Set ℝ)) ∈ C' ∩ (Subtype.val ⁻¹' X : Set (Set.univ : Set ℝ)) := by
        rw [hC']; exact hy
      exact ⟨⟨_, this.1, rfl⟩, hA hy⟩
