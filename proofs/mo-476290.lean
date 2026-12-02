import OMAStatements.S_mo_476290
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_476290.main := by
  intro C _ D _ F
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨G, ⟨adj⟩⟩
    exact adj.toEquivalence.isEquivalence_inverse
  · intro h
    exact ⟨F.inv, ⟨F.asEquivalence.symm.toAdjunction⟩⟩
  · rintro ⟨G, ⟨adj⟩⟩
    exact adj.toEquivalence.isEquivalence_functor
  · intro h
    exact ⟨F.inv, ⟨F.asEquivalence.toAdjunction⟩⟩

