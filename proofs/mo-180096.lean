import OMAStatements.S_mo_180096
import Mathlib
-- Credit: @pankajarm

open TensorProduct

namespace OMA.S_mo_180096

theorem solution' (I R : Type) [CommRing R] (V : I → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (D : Fibres (R := R) V) (g : ∀ i, V i ≃ₗ[R] V i) :
    TensorAut D g ↔ Equations D g := by
  constructor
  · rintro ⟨hu, ha, ht⟩
    refine ⟨?_, ?_⟩
    · intro i s hs
      rw [ha _ _ s hs, hu]
    · intro i j h v
      obtain ⟨e, he, hev⟩ := D.eval i j
      rw [← hev, ← hev, ha _ _ e he, ht]
  · rintro ⟨h1, h2⟩
    have hb : ∀ i j (f : V i →ₗ[R] V j), D.arrow i j f → ∀ v, g j (f v) = f (g i v) := by
      intro i j f hf v
      obtain ⟨s, hs, hsf⟩ := D.sectionOf i j f hf
      have e1 := h1 _ s hs
      have e2 := h2 i j (s (D.eps 1)) v
      rw [e1, hsf] at e2
      exact e2.symm
    refine ⟨?_, hb, ?_⟩
    · obtain ⟨s, hs, hse⟩ := D.identitySection
      have := h1 _ s hs
      rwa [hse] at this
    · intro i j v w
      obtain ⟨c, hc, hcv⟩ := D.curry i j
      have e2 := h2 j (D.prod i j) (c v) w
      rw [hb _ _ c hc, hcv, hcv] at e2
      exact e2.symm

end OMA.S_mo_180096

theorem OMA.solution : type_of% @OMA.S_mo_180096.main := by
  intro I R _ V _ _ D g
  exact OMA.S_mo_180096.solution' I R V D g
