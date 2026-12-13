import OMAStatements.S_mo_119098
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_119098.main := by
  have part1 : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S),
      (∀ x ∈ nonZeroDivisors R, IsUnit (f x)) →
      ∃! g : Localization (nonZeroDivisors R) →+* S,
        g.comp (algebraMap R (Localization (nonZeroDivisors R))) = f := by
    intro R S _ _ f hf
    refine ⟨IsLocalization.lift (M := nonZeroDivisors R) (fun y => hf y.1 y.2), ?_, ?_⟩
    · exact IsLocalization.lift_comp _
    · intro g hg
      apply IsLocalization.ringHom_ext (nonZeroDivisors R)
      rw [hg, IsLocalization.lift_comp]
  refine ⟨part1, ?_⟩
  intro R S _ _ f hf
  apply part1
  intro x hx
  exact IsLocalization.map_units (Localization (nonZeroDivisors S)) (⟨f x, hf x hx⟩ : nonZeroDivisors S)
