import OMAStatements.S_mo_209808
import Mathlib
-- Credit: @pankajarm

open FirstOrder FirstOrder.Language

namespace X219w3_209808

variable {L : Language} {M : Type*} [L.Structure M]

theorem sto_mono {B C : Set M} (hCB : C ⊆ B) {a b : M}
    (H : OMA.S_mo_209808.SameTypeOver (L := L) B a b) :
    OMA.S_mo_209808.SameTypeOver (L := L) C a b :=
  fun k φ c => H k φ (fun i => ⟨(c i).1, hCB (c i).2⟩)

theorem sto_equiv (B : Set M) : Equivalence (OMA.S_mo_209808.SameTypeOver (L := L) B) :=
  ⟨fun _ _ _ _ => Iff.rfl, fun H k φ c => (H k φ c).symm,
    fun H1 H2 k φ c => (H1 k φ c).trans (H2 k φ c)⟩

theorem key (A : Set M) (M₀ : L.ElementarySubstructure M) (hA : A ⊆ (M₀ : Set M))
    (hmin : ∀ N : L.ElementarySubstructure M, A ⊆ (N : Set M) → (M₀ : Set M) ⊆ (N : Set M))
    (a b : M) : Relation.EqvGen (OMA.S_mo_209808.LascarArc (L := L) A) a b ↔
      OMA.S_mo_209808.SameTypeOver (L := L) (M₀ : Set M) a b := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      obtain ⟨N, hN, H⟩ := hxy
      exact sto_mono (hmin N hN) H
    | refl x => exact (sto_equiv _).refl x
    | symm x y _ ih => exact (sto_equiv _).symm ih
    | trans x y z _ _ ih1 ih2 => exact (sto_equiv _).trans ih1 ih2
  · intro h
    exact Relation.EqvGen.rel _ _ ⟨M₀, hA, h⟩

end X219w3_209808

theorem OMA.solution : type_of% @OMA.S_mo_209808.main := by
  intro L M _ A M₀ hA hmin
  refine ⟨X219w3_209808.key A M₀ hA hmin, fun a b => ?_⟩
  rw [X219w3_209808.key A M₀ hA hmin]
  exact ⟨fun h => ⟨M₀, hA, h⟩, fun ⟨N, hN, H⟩ => X219w3_209808.sto_mono (hmin N hN) H⟩
