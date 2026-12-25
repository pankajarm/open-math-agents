import OMAStatements.S_mo_308970
import Mathlib

open CategoryTheory AlgebraicGeometry Limits Opposite
open OMA.S_mo_308970

universe u v w w'

namespace OMA_H_S

lemma sheafPart {E : Type v} [Category.{w'} E] (J : GrothendieckTopology E) (P : ObjectProperty E) (ha : HasAtlas J P)
    (hc : HasCommonRefinements J P) (F : Eᵒᵖ ⥤ Type w) (hF : Presieve.IsSheaf J F) :
    Function.Bijective (restrictSections P.ι F) := by
  classical
  let R : (T : E) → Sieve T := fun T =>
    { arrows := fun T' _ => ∃ S, P S ∧ Nonempty (T' ⟶ S)
      downward_closed := by
        rintro Y Z f ⟨S, hS, ⟨g⟩⟩ h
        exact ⟨S, hS, ⟨h ≫ g⟩⟩ }
  have hR : ∀ T, R T ∈ J T := by
    intro T
    obtain ⟨R', h1, h2⟩ := ha T
    exact J.superset_covering (fun Y f hf => h2 Y f hf) h1
  have sep : ∀ (T : E) (S : Sieve T), S ∈ J T → ∀ a b : F.obj (op T),
      (∀ (T' : E) (f : T' ⟶ T), S f → F.map f.op a = F.map f.op b) → a = b := by
    intro T S hS a b h
    exact (hF S hS).isSeparatedFor.ext (fun Y f hf => h Y f hf)
  constructor
  · intro x y hxy
    apply Subtype.ext
    funext T
    obtain ⟨T⟩ := T
    apply sep T (R T) (hR T)
    rintro T' f ⟨S, hS, ⟨g⟩⟩
    rw [x.2 f.op, y.2 f.op]
    have h1 : x.1 (op S) = y.1 (op S) := congrFun (congrArg Subtype.val hxy) (op ⟨S, hS⟩)
    rw [← x.2 g.op, ← y.2 g.op, h1]
  · intro y
    let val : (S : E) → P S → F.obj (op S) := fun S hS => y.1 (op ⟨S, hS⟩)
    have nat : ∀ (S S' : E) (hS : P S) (hS' : P S') (q : S ⟶ S'), F.map q.op (val S' hS') = val S hS := by
      intro S S' hS hS' q
      exact y.2 (ObjectProperty.homMk (X := ⟨S, hS⟩) (Y := ⟨S', hS'⟩) q).op
    have key : ∀ (T S₁ S₂ : E) (h₁ : P S₁) (h₂ : P S₂) (a₁ : T ⟶ S₁) (a₂ : T ⟶ S₂),
        F.map a₁.op (val S₁ h₁) = F.map a₂.op (val S₂ h₂) := by
      intro T S₁ S₂ h₁ h₂ a₁ a₂
      obtain ⟨Q, hQ, h⟩ := hc T S₁ S₂ a₁ a₂ h₁ h₂
      apply sep T Q hQ
      intro T' f hf
      obtain ⟨S, c, q₁, q₂, hS, e1, e2⟩ := h T' f hf
      rw [← FunctorToTypes.map_comp_apply, ← FunctorToTypes.map_comp_apply, ← op_comp, ← op_comp, e1, e2,
        op_comp, op_comp, FunctorToTypes.map_comp_apply, FunctorToTypes.map_comp_apply,
        nat S S₁ hS h₁, nat S S₂ hS h₂]
    let fam : (T : E) → Presieve.FamilyOfElements F (R T).arrows := fun T T' _ hf =>
      F.map (Classical.choice hf.choose_spec.2).op (val hf.choose hf.choose_spec.1)
    have famEq : ∀ (T T' : E) (f : T' ⟶ T) (hf : R T f) (S : E) (hS : P S) (g : T' ⟶ S),
        fam T f hf = F.map g.op (val S hS) := by
      intro T T' f hf S hS g
      exact key _ _ _ _ _ _ _
    have comp : ∀ T, (fam T).Compatible := by
      intro T
      rw [Presieve.compatible_iff_sieveCompatible]
      intro Y Z f g hf
      obtain ⟨S, hS, ⟨a⟩⟩ := id hf
      rw [famEq T Y f hf S hS a, famEq T Z (g ≫ f) _ S hS (g ≫ a), op_comp, FunctorToTypes.map_comp_apply]
    have am : ∀ T, ∃ z : F.obj (op T), (fam T).IsAmalgamation z := by
      intro T
      obtain ⟨z, hz, _⟩ := hF (R T) (hR T) (fam T) (comp T)
      exact ⟨z, hz⟩
    choose z hz using am
    have zres : ∀ (T T' : E) (f : T' ⟶ T) (S : E) (hS : P S) (g : T' ⟶ S),
        F.map f.op (z T) = F.map g.op (val S hS) := by
      intro T T' f S hS g
      have hf : R T f := ⟨S, hS, ⟨g⟩⟩
      rw [hz T f hf, famEq T T' f hf S hS g]
    refine ⟨⟨fun T => z T.unop, ?_⟩, ?_⟩
    · intro T₁ T₂ u
      apply sep T₂.unop (R _) (hR _)
      rintro T' f ⟨S, hS, ⟨g⟩⟩
      have h1 : F.map f.op (F.map u (z T₁.unop)) = F.map (f ≫ u.unop).op (z T₁.unop) := by
        rw [op_comp, FunctorToTypes.map_comp_apply]
        rfl
      rw [h1, zres _ _ _ S hS g, zres _ _ _ S hS g]
    · apply Subtype.ext
      funext S
      obtain ⟨⟨S, hS⟩⟩ := S
      have := zres S S (𝟙 S) S hS (𝟙 S)
      simp only [op_id, FunctorToTypes.map_id_apply] at this
      exact this

lemma memOver (X : Scheme.{u}) (T : Over X) (R : Sieve T)
    (h : ∀ t : T.left, ∃ V : T.left.Opens, t ∈ V ∧ R (Over.homMk V.ι rfl : Over.mk (V.ι ≫ T.hom) ⟶ T)) :
    R ∈ (Scheme.zariskiTopology.over X) T := by
  rw [GrothendieckTopology.mem_over_iff]
  choose V hV hR using h
  have hc : TopologicalSpace.IsOpenCover V := by
    rw [TopologicalSpace.IsOpenCover, eq_top_iff]
    intro t _
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨t, hV t⟩
  rw [Scheme.zariskiTopology, Scheme.mem_grothendieckTopology_iff]
  refine ⟨T.left.openCoverOfIsOpenCover V hc, ?_⟩
  rintro Y g ⟨t⟩
  rw [Sieve.overEquiv_iff]
  exact hR t

lemma part (X : Scheme.{u}) (P : ObjectProperty (Over X))
    (h1 : ∀ S : Over X, SmAff X S → P S) (h2 : ∀ S : Over X, P S → Aff X S)
    (h3 : ∀ S₁ S₂ : Over X, P S₁ → P S₂ → ∀ W : (pullback S₁.hom S₂.hom).Opens, IsAffineOpen W →
      P (Over.mk ((Scheme.Opens.ι W) ≫ pullback.fst S₁.hom S₂.hom ≫ S₁.hom)))
    (F : (Over X)ᵒᵖ ⥤ Type w) (hF : Presieve.IsSheaf (Scheme.zariskiTopology.over X) F) :
    Function.Bijective (restrictSections P.ι F) := by
  refine sheafPart _ P ?_ ?_ F hF
  · intro T
    let R : Sieve T :=
      { arrows := fun T' _ => ∃ S, P S ∧ Nonempty (T' ⟶ S)
        downward_closed := by
          rintro Y Z f ⟨S, hS, ⟨g⟩⟩ h
          exact ⟨S, hS, ⟨h ≫ g⟩⟩ }
    refine ⟨R, memOver X T R ?_, fun T' f hf => hf⟩
    intro t
    obtain ⟨_, ⟨U, hU, rfl⟩, htU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (T.hom t)) isOpen_univ
    refine ⟨T.hom ⁻¹ᵁ U, htU, Over.mk (Scheme.Opens.ι U), h1 _ ⟨hU, inferInstanceAs (Smooth (Scheme.Opens.ι U))⟩, ⟨?_⟩⟩
    exact Over.homMk (T.hom ∣_ U) (morphismRestrict_ι _ _)
  · intro T S₁ S₂ a₁ a₂ p1 p2
    let R : Sieve T :=
      { arrows := fun T' f => ∃ (S : Over X) (c : T' ⟶ S) (q₁ : S ⟶ S₁) (q₂ : S ⟶ S₂), P S ∧
          f ≫ a₁ = c ≫ q₁ ∧ f ≫ a₂ = c ≫ q₂
        downward_closed := by
          rintro Y Z f ⟨S, c, q₁, q₂, hS, e1, e2⟩ h
          exact ⟨S, h ≫ c, q₁, q₂, hS, by rw [Category.assoc, Category.assoc, e1],
            by rw [Category.assoc, Category.assoc, e2]⟩ }
    refine ⟨R, memOver X T R ?_, fun T' f hf => hf⟩
    intro t
    have w : a₁.left ≫ S₁.hom = a₂.left ≫ S₂.hom := by rw [Over.w a₁, Over.w a₂]
    let l := pullback.lift a₁.left a₂.left w
    obtain ⟨_, ⟨W, hW, rfl⟩, htW, -⟩ := (pullback S₁.hom S₂.hom).isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (l t)) isOpen_univ
    refine ⟨l ⁻¹ᵁ W, htW, Over.mk ((Scheme.Opens.ι W) ≫ pullback.fst S₁.hom S₂.hom ≫ S₁.hom),
      Over.homMk (l ∣_ W) ?_, Over.homMk ((Scheme.Opens.ι W) ≫ pullback.fst _ _) (by simp),
      Over.homMk ((Scheme.Opens.ι W) ≫ pullback.snd _ _) (by simp [pullback.condition]), h3 _ _ p1 p2 W hW, ?_, ?_⟩
    · have e : l ≫ pullback.fst S₁.hom S₂.hom = a₁.left := pullback.lift_fst _ _ _
      refine (morphismRestrict_ι_assoc l W _).trans ?_
      exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ S₁.hom) e).trans (Over.w a₁)))
    · have e : l ≫ pullback.fst S₁.hom S₂.hom = a₁.left := pullback.lift_fst _ _ _
      ext
      exact ((morphismRestrict_ι_assoc l W _).trans (congrArg (_ ≫ ·) e)).symm
    · have e : l ≫ pullback.snd S₁.hom S₂.hom = a₂.left := pullback.lift_snd _ _ _
      ext
      exact ((morphismRestrict_ι_assoc l W _).trans (congrArg (_ ≫ ·) e)).symm

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_308970.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X _
    have h : ∀ f : (Aff X).FullSubcategory, ∃ Z : StructuredArrow f (incl X),
        Nonempty (IsTerminal Z) ∧ IsIso Z.right.obj.hom := by
      intro f
      let B : (SmAff X).FullSubcategory := ⟨Over.mk (𝟙 X), ‹IsAffine X›, inferInstanceAs (Smooth (𝟙 X))⟩
      let m : f ⟶ (incl X).obj B := ObjectProperty.homMk (Over.mkIdTerminal.from f.obj)
      refine ⟨StructuredArrow.mk m, ⟨?_⟩, inferInstanceAs (IsIso (𝟙 X))⟩
      refine IsTerminal.ofUniqueHom (fun g => StructuredArrow.homMk
        (ObjectProperty.homMk (Over.mkIdTerminal.from g.right.obj)) ?_) (fun g k => ?_)
      · apply ObjectProperty.hom_ext
        exact Over.mkIdTerminal.hom_ext _ _
      · apply StructuredArrow.hom_ext
        apply ObjectProperty.hom_ext
        exact Over.mkIdTerminal.hom_ext _ _
    refine ⟨h, ⟨fun d => ?_⟩⟩
    obtain ⟨Z, ⟨hZ⟩, _⟩ := h d
    exact isConnected_of_isTerminal _ hZ
  · intro X
    constructor
    · rintro ⟨T, ⟨hT⟩⟩
      have mono : Mono T.obj.hom := by
        constructor
        intro Y a b hab
        refine Scheme.Cover.hom_ext Y.affineCover a b (fun i => ?_)
        let A : (Aff X).FullSubcategory := ⟨Over.mk (Y.affineCover.f i ≫ a ≫ T.obj.hom),
          inferInstanceAs (IsAffine (Y.affineCover.X i))⟩
        let p : A ⟶ T := ObjectProperty.homMk (Over.homMk (Y.affineCover.f i ≫ a) (Category.assoc _ _ _))
        let q : A ⟶ T := ObjectProperty.homMk (Over.homMk (Y.affineCover.f i ≫ b)
          (by
            show (Y.affineCover.f i ≫ b) ≫ T.obj.hom = Y.affineCover.f i ≫ a ≫ T.obj.hom
            rw [Category.assoc, hab]))
        exact congrArg (fun k : A ⟶ T => k.hom.left) (hT.hom_ext p q)
      have sec : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ s : (U : Scheme) ⟶ T.obj.left, s ≫ T.obj.hom = (Scheme.Opens.ι U) := by
        intro x
        obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
          (Set.mem_univ x) isOpen_univ
        let A : (Aff X).FullSubcategory := ⟨Over.mk (Scheme.Opens.ι U), hU⟩
        exact ⟨U, hx, (hT.from A).hom.left, Over.w (hT.from A).hom⟩
      choose U hx s hs using sec
      have hc : TopologicalSpace.IsOpenCover U := by
        rw [TopologicalSpace.IsOpenCover, eq_top_iff]
        intro t _
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨t, hx t⟩
      let 𝒰 := X.openCoverOfIsOpenCover U hc
      let g := Scheme.Cover.glueMorphisms 𝒰 s (fun x y => by
        rw [← cancel_mono T.obj.hom]
        refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        refine (congrArg (_ ≫ ·) (hs x)).trans (Eq.trans ?_ (congrArg (_ ≫ ·) (hs y)).symm)
        exact pullback.condition)
      have hg : g ≫ T.obj.hom = 𝟙 X := by
        refine Scheme.Cover.hom_ext 𝒰 _ _ (fun i => ?_)
        have e : 𝒰.f i ≫ g = s i := Scheme.Cover.ι_glueMorphisms 𝒰 s _ i
        refine (Category.assoc _ _ _).symm.trans ?_
        rw [e, Category.comp_id]
        exact hs i
      have : IsSplitEpi T.obj.hom := IsSplitEpi.mk' ⟨g, hg⟩
      have : IsIso T.obj.hom := isIso_of_mono_of_isSplitEpi _
      have : IsAffine T.obj.left := T.property
      exact IsAffine.of_isIso (inv T.obj.hom)
    · intro _
      refine ⟨⟨Over.mk (𝟙 X), ‹IsAffine X›⟩, ⟨IsTerminal.ofUniqueHom
        (fun g => ObjectProperty.homMk (Over.mkIdTerminal.from g.obj)) (fun g k => ?_)⟩⟩
      apply ObjectProperty.hom_ext
      exact Over.mkIdTerminal.hom_ext _ _
  · intro E _ J P ha hc F hF
    exact OMA_H_S.sheafPart J P ha hc F hF
  · intro X F hF
    have hA : Function.Bijective (restrictSections (Aff X).ι F) := by
      refine OMA_H_S.part X (Aff X) (fun S h => h.1) (fun S h => h) (fun S₁ S₂ _ _ W hW => ?_) F hF
      exact hW
    have hS : Function.Bijective (restrictSections (SmAff X).ι F) := by
      refine OMA_H_S.part X (SmAff X) (fun S h => h) (fun S h => h.1) (fun S₁ S₂ p1 p2 W hW => ?_) F hF
      have : Smooth S₁.hom := p1.2
      have : Smooth S₂.hom := p2.2
      refine ⟨hW, ?_⟩
      show Smooth ((Scheme.Opens.ι W) ≫ pullback.fst S₁.hom S₂.hom ≫ S₁.hom)
      infer_instance
    refine ⟨?_, hA, hS, ?_⟩
    · constructor
      · intro x y hxy
        apply Subtype.ext
        funext T
        rw [← x.2 (Over.mkIdTerminal.from T.unop).op, ← y.2 (Over.mkIdTerminal.from T.unop).op]
        exact congrArg _ hxy
      · intro a
        refine ⟨⟨fun T => F.map (Over.mkIdTerminal.from T.unop).op a, ?_⟩, ?_⟩
        · intro T₁ T₂ f
          have : (Over.mkIdTerminal.from T₂.unop).op = (Over.mkIdTerminal.from T₁.unop).op ≫ f :=
            Quiver.Hom.unop_inj (Over.mkIdTerminal.hom_ext _ _)
          dsimp only
          rw [this, FunctorToTypes.map_comp_apply]
        · show F.map (Over.mkIdTerminal.from (Over.mk (𝟙 X))).op a = a
          have : Over.mkIdTerminal.from (Over.mk (𝟙 X)) = 𝟙 _ := Over.mkIdTerminal.hom_ext _ _
          rw [this, op_id, FunctorToTypes.map_id_apply]
    · constructor
      · intro a b hab
        obtain ⟨a', rfl⟩ := hA.2 a
        obtain ⟨b', rfl⟩ := hA.2 b
        have : a' = b' := hS.1 hab
        rw [this]
      · intro c
        obtain ⟨d, hd⟩ := hS.2 c
        exact ⟨restrictSections (Aff X).ι F d, hd⟩
