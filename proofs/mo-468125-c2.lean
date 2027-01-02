import OMAStatements.S_mo_468125_c2
import Mathlib

namespace KentPost
open CategoryTheory OMA.S_mo_468125_c2

variable {C D : Type} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)

abbrev cst (a : C) : Discrete PUnit.{1} ⥤ C := (Functor.const _).obj a

lemma cons_post (h : Conservative F) (X : Type) [SmallCategory X] : Conservative (post F X) := by
  intro P Q t ht
  have hx : ∀ x, IsIso (t.app x) := by
    intro x
    apply h
    have h1 : IsIso (((post F X).map t).app x) := inferInstance
    simpa using h1
  exact NatIso.isIso_of_isIso_app t

lemma cons_of_post (h : ∀ (X : Type) [SmallCategory X], Conservative (post F X)) :
    Conservative F := by
  intro a b f hf
  let t : cst a ⟶ cst b := (Functor.const _).map f
  have h1 : IsIso ((post F (Discrete PUnit.{1})).map t) := by
    have : ∀ x, IsIso (((post F (Discrete PUnit.{1})).map t).app x) := by
      intro x
      simpa [t] using hf
    exact NatIso.isIso_of_isIso_app _
  have h2 : IsIso t := h _ t h1
  have h3 : IsIso (t.app ⟨PUnit.unit⟩) := inferInstance
  simpa [t] using h3

lemma lift_iso (h : Pseudomonic F) {X : Type} [SmallCategory X] (P Q : X ⥤ C)
    (e : P ⋙ F ≅ Q ⋙ F) : ∃ i : P ≅ Q, (post F X).mapIso i = e := by
  obtain ⟨hf, hi⟩ := h
  choose i hi' using fun x => hi (P.obj x) (Q.obj x) (e.app x)
  have hh : ∀ x, F.map (i x).hom = e.hom.app x := fun x => by
    have := congrArg Iso.hom (hi' x)
    simpa using this
  refine ⟨NatIso.ofComponents i ?_, ?_⟩
  · intro x y f
    apply F.map_injective
    rw [F.map_comp, F.map_comp, hh, hh]
    exact e.hom.naturality f
  · ext x
    simpa using hh x

lemma pseudo_post (h : Pseudomonic F) (X : Type) [SmallCategory X] :
    Pseudomonic (post F X) := by
  refine ⟨⟨?_⟩, fun P Q e => lift_iso F h P Q e⟩
  intro P Q s t hst
  have := h.1
  ext x
  apply F.map_injective
  have := congrArg (fun r => NatTrans.app r x) hst
  simpa using this

lemma pseudo_of_post (h : ∀ (X : Type) [SmallCategory X], Pseudomonic (post F X)) :
    Pseudomonic F := by
  obtain ⟨hf, hi⟩ := h (Discrete PUnit.{1})
  constructor
  · refine ⟨fun {a b} f g hfg => ?_⟩
    have key := (post F (Discrete PUnit.{1})).map_injective
      (a₁ := ((Functor.const _).map f : cst a ⟶ cst b))
      (a₂ := ((Functor.const _).map g : cst a ⟶ cst b)) (by ext x; simpa using hfg)
    have := congrArg (fun r => NatTrans.app r ⟨PUnit.unit⟩) key
    simpa using this
  · intro a b e
    let e' : (post F (Discrete PUnit.{1})).obj (cst a) ≅ (post F (Discrete PUnit.{1})).obj (cst b) :=
      NatIso.ofComponents (fun _ => e) (by
        intro x y f
        simp)
    obtain ⟨i, hi⟩ := hi _ _ e'
    refine ⟨i.app ⟨PUnit.unit⟩, ?_⟩
    ext
    have := congrArg (fun r : _ ≅ _ => NatTrans.app r.hom ⟨PUnit.unit⟩) hi
    simpa [e'] using this

lemma surj_post : (∀ (X : Type) [SmallCategory X], (post F X).EssSurj) ↔
    ∃ S : D ⥤ C, Nonempty (S ⋙ F ≅ 𝟭 D) := by
  constructor
  · intro h
    have := h D
    exact ⟨(post F D).objPreimage (𝟭 D), ⟨(post F D).objObjPreimageIso (𝟭 D)⟩⟩
  · rintro ⟨S, ⟨e⟩⟩ X _
    refine ⟨fun P => ⟨P ⋙ S, ⟨?_⟩⟩⟩
    exact Functor.associator P S F ≪≫ Functor.isoWhiskerLeft P e ≪≫ P.rightUnitor

lemma surj_pre : (∀ (X : Type) [SmallCategory X], (pre F X).EssSurj) ↔
    ∃ R : D ⥤ C, Nonempty (F ⋙ R ≅ 𝟭 C) := by
  constructor
  · intro h
    have := h C
    exact ⟨(pre F C).objPreimage (𝟭 C), ⟨(pre F C).objObjPreimageIso (𝟭 C)⟩⟩
  · rintro ⟨R, ⟨e⟩⟩ X _
    refine ⟨fun P => ⟨R ⋙ P, ⟨?_⟩⟩⟩
    exact (Functor.associator F R P).symm ≪≫ Functor.isoWhiskerRight e P ≪≫ P.leftUnitor

end KentPost

theorem OMA.solution : type_of% @OMA.S_mo_468125_c2.main := by
  intro C D _ _ F
  exact ⟨⟨KentPost.cons_of_post F, fun h X _ => KentPost.cons_post F h X⟩,
    ⟨KentPost.pseudo_of_post F, fun h X _ => KentPost.pseudo_post F h X⟩,
    fun h X _ P Q ⟨e⟩ => (KentPost.lift_iso F h P Q e).elim fun i _ => ⟨i⟩,
    KentPost.surj_post F, KentPost.surj_pre F⟩
