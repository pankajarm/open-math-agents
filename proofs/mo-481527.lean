import OMAStatements.S_mo_481527
import Mathlib

namespace OMA.W225

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

theorem iso_of_reflections {C : Type u₁} [Category.{v₁} C] (P : ObjectProperty C) (F G : C ⥤ C)
    (α : ∀ X, X ⟶ F.obj X) (β : ∀ X, X ⟶ G.obj X)
    (hα : ∀ {X Y : C} (f : X ⟶ Y), f ≫ α Y = α X ≫ F.map f)
    (hβ : ∀ {X Y : C} (f : X ⟶ Y), f ≫ β Y = β X ≫ G.map f)
    (hF : ∀ X, P (F.obj X)) (hG : ∀ X, P (G.obj X))
    (bα : ∀ X Z, P Z → Function.Bijective (fun g : F.obj X ⟶ Z => α X ≫ g))
    (bβ : ∀ X Z, P Z → Function.Bijective (fun g : G.obj X ⟶ Z => β X ≫ g)) :
    Nonempty (F ≅ G) := by
  choose τ hτ0 using fun X => (bα X (G.obj X) (hG X)).2 (β X)
  choose τ' hτ0' using fun X => (bβ X (F.obj X) (hF X)).2 (α X)
  have hτ : ∀ X, α X ≫ τ X = β X := hτ0
  have hτ' : ∀ X, β X ≫ τ' X = α X := hτ0'
  refine ⟨NatIso.ofComponents (fun X => ⟨τ X, τ' X, ?_, ?_⟩) ?_⟩
  · apply (bα X _ (hF X)).1
    show α X ≫ (τ X ≫ τ' X) = α X ≫ 𝟙 _
    rw [← Category.assoc, hτ, hτ', Category.comp_id]
  · apply (bβ X _ (hG X)).1
    show β X ≫ (τ' X ≫ τ X) = β X ≫ 𝟙 _
    rw [← Category.assoc, hτ', hτ, Category.comp_id]
  · intro X Y f
    apply (bα X _ (hG Y)).1
    show α X ≫ (F.map f ≫ τ Y) = α X ≫ (τ X ≫ G.map f)
    rw [← Category.assoc, ← hα, Category.assoc, hτ, ← Category.assoc, hτ]
    exact hβ f

theorem unit_bij {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (i : D ⥤ C) [Reflective i] (X Z : C) (hZ : i.essImage Z) :
    Function.Bijective
      (fun g : (reflector i ⋙ i).obj X ⟶ Z => (reflectorAdjunction i).unit.app X ≫ g) := by
  obtain ⟨d, ⟨e⟩⟩ := hZ
  constructor
  · intro g1 g2 h
    have h' : (reflectorAdjunction i).unit.app X ≫ g1 = (reflectorAdjunction i).unit.app X ≫ g2 := h
    have e1 : ((reflectorAdjunction i).homEquiv X d) (i.preimage (g1 ≫ e.inv)) =
        ((reflectorAdjunction i).homEquiv X d) (i.preimage (g2 ≫ e.inv)) := by
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_preimage,
        Functor.map_preimage, ← Category.assoc, ← Category.assoc, h']
    have e2 := congrArg i.map (((reflectorAdjunction i).homEquiv X d).injective e1)
    rw [Functor.map_preimage, Functor.map_preimage] at e2
    exact (cancel_mono e.inv).mp e2
  · intro h
    refine ⟨i.map (((reflectorAdjunction i).homEquiv X d).symm (h ≫ e.inv)) ≫ e.hom, ?_⟩
    show (reflectorAdjunction i).unit.app X ≫
      i.map (((reflectorAdjunction i).homEquiv X d).symm (h ≫ e.inv)) ≫ e.hom = h
    have hu := (reflectorAdjunction i).homEquiv_unit (X := X) (Y := d)
      (f := ((reflectorAdjunction i).homEquiv X d).symm (h ≫ e.inv))
    rw [Equiv.apply_symm_apply] at hu
    rw [← Category.assoc, ← hu, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem preserves {C : Type u₁} [Category.{v₁} C] (W W' : MorphismProperty C) (Z LZ : C)
    (η : Z ⟶ LZ) (hη : W.isLocal.isLocal η) (hZ : W'.isLocal Z)
    (col : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W' f →
      W.isLocal.isLocal.isColocal X ∧ W.isLocal.isLocal.isColocal Y) : W'.isLocal LZ := by
  intro A B f hf
  obtain ⟨cA, cB⟩ := col f hf
  have bA : Function.Bijective (fun u : A ⟶ Z => u ≫ η) := cA η hη
  have bB : Function.Bijective (fun u : B ⟶ Z => u ≫ η) := cB η hη
  have bZ : Function.Bijective (fun g : B ⟶ Z => f ≫ g) := hZ f hf
  constructor
  · intro g g' h
    have h' : f ≫ g = f ≫ g' := h
    obtain ⟨u, hu⟩ := bB.2 g
    obtain ⟨u', hu'⟩ := bB.2 g'
    have hu1 : u ≫ η = g := hu
    have hu2 : u' ≫ η = g' := hu'
    rw [← hu1, ← hu2, ← Category.assoc, ← Category.assoc] at h'
    have h2 : f ≫ u = f ≫ u' := bA.1 h'
    have h3 : u = u' := bZ.1 h2
    rw [← hu1, ← hu2, h3]
  · intro h
    obtain ⟨v, hv⟩ := bA.2 h
    obtain ⟨u, hu⟩ := bZ.2 v
    have hv1 : v ≫ η = h := hv
    have hu1 : f ≫ u = v := hu
    refine ⟨u ≫ η, ?_⟩
    show f ≫ u ≫ η = h
    rw [← Category.assoc, hu1, hv1]

theorem aux {C : Type u₁} [Category.{v₁} C] {D₁ : Type u₂} [Category.{v₂} D₁]
    {D₂ : Type u₃} [Category.{v₃} D₂]
    (W₁ W₂ : MorphismProperty C) (i₁ : D₁ ⥤ C) (i₂ : D₂ ⥤ C)
    [Reflective i₁] [Reflective i₂]
    (h₁ : i₁.essImage = W₁.isLocal) (h₂ : i₂.essImage = W₂.isLocal)
    (colocal₁ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W₁ f →
      W₂.isLocal.isLocal.isColocal X ∧ W₂.isLocal.isLocal.isColocal Y)
    (colocal₂ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W₂ f →
      W₁.isLocal.isLocal.isColocal X ∧ W₁.isLocal.isLocal.isColocal Y) :
    Nonempty (((reflector i₁ ⋙ i₁) ⋙ (reflector i₂ ⋙ i₂)) ≅
      ((reflector i₂ ⋙ i₂) ⋙ (reflector i₁ ⋙ i₁))) := by
  have b1 : ∀ X Z, W₁.isLocal Z → Function.Bijective
      (fun g : (reflector i₁ ⋙ i₁).obj X ⟶ Z => (reflectorAdjunction i₁).unit.app X ≫ g) :=
    fun X Z hZ => unit_bij i₁ X Z (h₁ ▸ hZ)
  have b2 : ∀ X Z, W₂.isLocal Z → Function.Bijective
      (fun g : (reflector i₂ ⋙ i₂).obj X ⟶ Z => (reflectorAdjunction i₂).unit.app X ≫ g) :=
    fun X Z hZ => unit_bij i₂ X Z (h₂ ▸ hZ)
  have l1 : ∀ X, W₁.isLocal ((reflector i₁ ⋙ i₁).obj X) := fun X => by
    rw [← h₁]; exact i₁.obj_mem_essImage _
  have l2 : ∀ X, W₂.isLocal ((reflector i₂ ⋙ i₂).obj X) := fun X => by
    rw [← h₂]; exact i₂.obj_mem_essImage _
  have p1 : ∀ Z, W₂.isLocal Z → W₂.isLocal ((reflector i₁ ⋙ i₁).obj Z) := fun Z hZ =>
    preserves W₁ W₂ Z _ ((reflectorAdjunction i₁).unit.app Z) (fun T hT => b1 Z T hT) hZ colocal₂
  have p2 : ∀ Z, W₁.isLocal Z → W₁.isLocal ((reflector i₂ ⋙ i₂).obj Z) := fun Z hZ =>
    preserves W₂ W₁ Z _ ((reflectorAdjunction i₂).unit.app Z) (fun T hT => b2 Z T hT) hZ colocal₁
  refine iso_of_reflections (fun Z => W₁.isLocal Z ∧ W₂.isLocal Z) _ _
    (fun X => (reflectorAdjunction i₁).unit.app X ≫
      (reflectorAdjunction i₂).unit.app ((reflector i₁ ⋙ i₁).obj X))
    (fun X => (reflectorAdjunction i₂).unit.app X ≫
      (reflectorAdjunction i₁).unit.app ((reflector i₂ ⋙ i₂).obj X))
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro X Y f
    have n1 := (reflectorAdjunction i₁).unit.naturality f
    have n2 := (reflectorAdjunction i₂).unit.naturality ((reflector i₁ ⋙ i₁).map f)
    simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at n1 n2 ⊢
    rw [← Category.assoc, n1, Category.assoc, n2, Category.assoc]
  · intro X Y f
    have n1 := (reflectorAdjunction i₂).unit.naturality f
    have n2 := (reflectorAdjunction i₁).unit.naturality ((reflector i₂ ⋙ i₂).map f)
    simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at n1 n2 ⊢
    rw [← Category.assoc, n1, Category.assoc, n2, Category.assoc]
  · intro X
    exact ⟨p2 _ (l1 X), l2 _⟩
  · intro X
    exact ⟨l1 _, p1 _ (l2 X)⟩
  · intro X Z hZ
    have := (b1 X Z hZ.1).comp (b2 ((reflector i₁ ⋙ i₁).obj X) Z hZ.2)
    show Function.Bijective (fun g : (reflector i₂ ⋙ i₂).obj ((reflector i₁ ⋙ i₁).obj X) ⟶ Z =>
      ((reflectorAdjunction i₁).unit.app X ≫
        (reflectorAdjunction i₂).unit.app ((reflector i₁ ⋙ i₁).obj X)) ≫ g)
    simp only [Category.assoc]
    exact this
  · intro X Z hZ
    have := (b2 X Z hZ.2).comp (b1 ((reflector i₂ ⋙ i₂).obj X) Z hZ.1)
    show Function.Bijective (fun g : (reflector i₁ ⋙ i₁).obj ((reflector i₂ ⋙ i₂).obj X) ⟶ Z =>
      ((reflectorAdjunction i₂).unit.app X ≫
        (reflectorAdjunction i₁).unit.app ((reflector i₂ ⋙ i₂).obj X)) ≫ g)
    simp only [Category.assoc]
    exact this

end OMA.W225

theorem OMA.solution : type_of% @OMA.S_mo_481527.main := OMA.W225.aux
