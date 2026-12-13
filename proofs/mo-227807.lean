import OMAStatements.S_mo_227807
import Mathlib
-- Credit: @pankajarm

namespace OMA.X202W4E

theorem adjoin_comm {R M : Type} [CommRing R] [Ring M] [Algebra R M] (s : Set M)
    (hs : ∀ a ∈ s, ∀ b ∈ s, Commute a b) :
    ∀ y ∈ Algebra.adjoin R s, ∀ z ∈ Algebra.adjoin R s, y * z = z * y := by
  intro y hy z hz
  have h1 : ∀ b ∈ s, Commute z b := fun b hb =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hz (fun c hc => hs b hb c hc)).symm
  exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy h1).symm.eq

end OMA.X202W4E

theorem OMA.solution : type_of% @OMA.S_mo_227807.main := by
  intro R M _ _ _ A hA
  constructor
  · intro hmax x
    constructor
    · intro hx
      let s : Set M := (A : Set M) ∪ {x}
      have hs : ∀ a ∈ s, ∀ b ∈ s, Commute a b := by
        rintro a (ha | ha) b (hb | hb)
        · exact hA a ha b hb
        · rw [Set.mem_singleton_iff] at hb; subst hb; exact hx a ha
        · rw [Set.mem_singleton_iff] at ha; subst ha; exact (hx b hb).symm
        · rw [Set.mem_singleton_iff] at ha hb; rw [ha, hb]
      have hAB : A ≤ Algebra.adjoin R s := fun a ha =>
        Algebra.subset_adjoin (Set.mem_union_left _ ha)
      have hB := hmax _ (OMA.X202W4E.adjoin_comm s hs) hAB
      rw [← hB]
      exact Algebra.subset_adjoin (Set.mem_union_right _ rfl)
    · intro hx a ha
      exact hA a ha x hx
  · intro hcent B hB hAB
    apply le_antisymm _ hAB
    intro x hx
    exact (hcent x).1 fun a ha => hB a (hAB ha) x hx
