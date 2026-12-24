import OMAStatements.S_mo_252388
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_252388.main := by
  intro A B C D _ _ _ _ F G H I _ _ _ h
  obtain ⟨e⟩ := h
  have : (F.comp (G.comp (H.comp I))).IsEquivalence :=
    CategoryTheory.Functor.isEquivalence_of_iso e.symm
  exact CategoryTheory.Functor.isEquivalence_of_comp_right F (G.comp (H.comp I))
