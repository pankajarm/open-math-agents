import OMAStatements.S_mo_328451
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_328451.main := by
  intro F D _ _ f hf
  constructor
  · rintro ⟨x, y, hxy, h⟩
    exact Fintype.card_lt_of_surjective_not_injective f hf (fun hi => hxy (hi h))
  · intro h
    by_contra hc
    have hi : Function.Injective f := fun x y e => by
      by_contra ne
      exact hc ⟨x, y, ne, e⟩
    exact absurd (Fintype.card_le_of_injective f hi) (not_le.mpr h)
