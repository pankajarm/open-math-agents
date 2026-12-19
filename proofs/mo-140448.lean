import OMAStatements.S_mo_140448
import Mathlib

theorem OMA.W3012.passport : OMA.S_mo_140448.HasPassport ([3, 3, 1, 1] : Multiset ℕ)
    ([2, 2, 2, 1, 1] : Multiset ℕ) OMA.S_mo_140448.firstTree := by
  unfold OMA.S_mo_140448.HasPassport OMA.S_mo_140448.firstTree
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

theorem OMA.solution : type_of% @OMA.S_mo_140448.main := by
  classical
  refine ⟨⟨fun n b w => Finset.univ.filter (fun p => OMA.S_mo_140448.HasPassport b w p), ?_⟩,
    OMA.W3012.passport, ⟨Equiv.swap 0 1 * Equiv.swap 4 6 * Equiv.swap 5 7, ?_, ?_⟩⟩
  · intro n b w p
    simp
  · unfold OMA.S_mo_140448.firstTree; decide
  · unfold OMA.S_mo_140448.firstTree; decide
