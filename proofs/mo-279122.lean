import OMAStatements.S_mo_279122
import Mathlib
-- Credit: @pankajarm
namespace OMA.X217w8C

theorem union_sup {X L : Type} [CompleteLattice L] (A : Set X → L)
    (hU : ∀ U V : Set X, A (U ∪ V) = A U ⊔ A V) (s : Finset (Set X)) (hs : s.Nonempty) :
    A (⋃ U ∈ s, U) = s.sup A := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.sup_cons, ← ih, ← hU]
    congr 1
    ext x
    simp

theorem remove_fin {X L : Type} [CompleteLattice L] (A : Set X → L)
    (hR : ∀ (U : Set X) (p : X), A U ≤ A (U \ {p})) (F : Finset X) :
    ∀ U : Set X, A U ≤ A (U \ (F : Set X)) := by
  classical
  induction F using Finset.induction_on with
  | empty => intro U; simp
  | insert a F ha ih =>
    intro U
    refine (ih U).trans ((hR _ a).trans (le_of_eq ?_))
    congr 1
    ext x
    simp only [Set.mem_sdiff, Finset.coe_insert, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]
    tauto

end OMA.X217w8C

theorem OMA.solution : type_of% @OMA.S_mo_279122.main := by
  intro X L _ A hmono hU
  refine ⟨fun s hs => ⟨OMA.X217w8C.union_sup A hU s hs, fun W hW => ?_⟩, ?_⟩
  · rw [← OMA.X217w8C.union_sup A hU s hs]
    exact hmono hW
  · intro hR 𝒥 I I' hI hI' ⟨F, hF⟩
    apply le_antisymm
    · exact sup_le (le_iSup₂_of_le I hI le_rfl) (le_iSup₂_of_le I' hI' le_rfl)
    · refine iSup₂_le (fun J _ => ?_)
      calc A J ≤ A Set.univ := hmono (Set.subset_univ _)
        _ ≤ A (Set.univ \ (F : Set X)) := OMA.X217w8C.remove_fin A hR F _
        _ ≤ A (I ∪ I') := hmono (fun x hx => hF x (by simpa using hx))
        _ = A I ⊔ A I' := hU I I'
