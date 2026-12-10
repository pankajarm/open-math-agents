import OMAStatements.S_mo_502111
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_502111.main := by
  refine ⟨?_, ?_⟩
  · intro C D _ _ L R adj _ _
    constructor
    · intro hL X
      refine ⟨L.obj X, adj.unit.app X, ⟨fun {W} g h hgh => ?_⟩⟩
      apply L.map_injective
      have := congrArg (adj.homEquiv _ _).symm hgh
      simpa [Adjunction.homEquiv_counit] using this
    · intro h
      constructor
      intro X X' f g hfg
      obtain ⟨Y, m, hm⟩ := h X'
      have key : ∀ k : X ⟶ X', k ≫ m = adj.homEquiv _ _ (L.map k ≫ (adj.homEquiv _ _).symm m) := by
        intro k
        rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
      have : f ≫ m = g ≫ m := by rw [key f, key g, hfg]
      exact (cancel_mono m).1 this
  · refine ⟨TopCat.trivial, ⟨TopCat.adj₂⟩, inferInstance, ?_, ?_, ?_⟩
    · exact ⟨fun {X Y} f => ⟨TypeCat.ofHom (fun x => f x), by ext; rfl⟩⟩
    · exact ⟨fun {X Y} f g h => by
        ext x
        exact congrArg (fun φ => φ.hom x) h⟩
    · intro hF
      obtain ⟨g, hg⟩ := (forget TopCat.{0}).map_surjective
        (X := TopCat.trivial.obj Bool) (Y := TopCat.discrete.obj Bool) (TypeCat.ofHom (id : Bool → Bool))
      have hc := g.hom.continuous
      have hgx : ∀ x : Bool, g x = x := fun x => by
        have := congrArg (fun φ => TypeCat.Hom.hom φ x) hg
        exact this
      have ho : @IsOpen Bool ⊤ ((fun x : Bool => g x) ⁻¹' {true}) :=
        hc.isOpen_preimage _ (isOpen_discrete _)
      rw [TopologicalSpace.isOpen_top_iff] at ho
      rcases ho with ho | ho
      · have : true ∈ ((fun x : Bool => g x) ⁻¹' {true}) := by
          show g true = true
          exact hgx true
        rw [ho] at this; exact this
      · have : false ∈ ((fun x : Bool => g x) ⁻¹' {true}) := by rw [ho]; trivial
        have h2 : g false = true := this
        rw [hgx] at h2
        exact Bool.false_ne_true h2
