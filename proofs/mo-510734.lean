import OMAStatements.S_mo_510734
import Mathlib

namespace OMA.W272K

open CategoryTheory

universe u

theorem mono_of_factor {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)
    (X : C ⥤ Type u) (c : C) (G : D ⥤ Type u) (β : X ⟶ F ⋙ G)
    (hβ : Function.Injective (β.app c)) : Mono ((F.lanUnit.app X).app c) := by
  have fac := Functor.descOfIsLeftKanExtension_fac_app (F.lan.obj X) (F.lanUnit.app X) G β c
  rw [mono_iff_injective]
  intro x y hxy
  apply hβ
  rw [← fac, types_comp_apply, types_comp_apply, hxy]

theorem part1a {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)
    [F.Full] [F.Faithful] (X : C ⥤ Type u) (c : C) : Mono ((F.lanUnit.app X).app c) := by
  have h := Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension (F := X) (F.lan.obj X)
    (F.lanUnit.app X)
  have := (h (F.obj c)).isIso_hom_app
  exact IsIso.mono_of_iso _

theorem part1b {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)
    (hF : ∀ (X : C ⥤ Type u) (c : C), Mono ((F.lanUnit.app X).app c)) : F.Faithful := by
  refine ⟨fun {c' c} f g hfg => ?_⟩
  let X : C ⥤ Type u := coyoneda.obj (Opposite.op c')
  have hm := hF X c
  rw [mono_iff_injective] at hm
  have nat : ∀ k : c' ⟶ c, ((F.lanUnit.app X).app c) k =
      ((F.lan.obj X).map (F.map k)) (((F.lanUnit.app X).app c') (𝟙 c')) := by
    intro k
    have := congrArg (fun m => m (𝟙 c')) ((F.lanUnit.app X).naturality k)
    simpa [X] using this
  apply hm
  rw [nat f, nat g, hfg]

end OMA.W272K

namespace OMA.W272K

open CategoryTheory

/-- functor for part 3 -/
def X3 : Bool ⥤ Type where
  obj b := {x : Bool // b = true → x = false}
  map {b b'} _ := TypeCat.ofHom fun x => ⟨x.1 && !b', by intro h; simp [h]⟩
  map_id b := by
    ext x
    rcases x with ⟨x, hx⟩
    cases b <;> simp_all
  map_comp {a b c} f g := by
    ext x
    rcases x with ⟨x, hx⟩
    have h1 := leOfHom f
    have h2 := leOfHom g
    cases a <;> cases b <;> cases c <;> simp_all; exact absurd h2 (by decide)

def F3 : Bool ⥤ Discrete PUnit.{1} := Functor.star Bool

theorem part3 : ∃ (C D : Type) (_ : SmallCategory C) (_ : SmallCategory D) (F : C ⥤ D),
    F.Faithful ∧ ¬ (∀ (X : C ⥤ Type) (c : C), Mono ((F.lanUnit.app X).app c)) := by
  refine ⟨Bool, Discrete PUnit.{1}, inferInstance, inferInstance, F3,
    ⟨fun {a b} f g _ => Subsingleton.elim f g⟩, fun h => ?_⟩
  have hm := h X3 false
  rw [mono_iff_injective] at hm
  let φ : (false : Bool) ⟶ true := homOfLE (by decide)
  have hφ : F3.map φ = 𝟙 _ := Subsingleton.elim _ _
  have key : X3.map φ ≫ (F3.lanUnit.app X3).app true = (F3.lanUnit.app X3).app false := by
    have := (F3.lanUnit.app X3).naturality φ
    refine this.trans ?_
    have h2 : ((F3.lan ⋙ (Functor.whiskeringLeft _ _ _).obj F3).obj X3).map φ = 𝟙 _ := by
      exact (congrArg (fun m => (F3.lan.obj X3).map m) hφ).trans (CategoryTheory.Functor.map_id _ _)
    rw [h2]
    exact Category.comp_id _
  have e : (F3.lanUnit.app X3).app false ⟨true, by simp⟩ =
      (F3.lanUnit.app X3).app false ⟨false, by simp⟩ := by
    have k0 := ConcreteCategory.congr_hom key ⟨true, by simp⟩
    have k1 := ConcreteCategory.congr_hom key ⟨false, by simp⟩
    exact k0.symm.trans (Eq.trans rfl k1)
  have := congrArg Subtype.val (hm e)
  simp at this

end OMA.W272K

namespace OMA.W272K

open CategoryTheory

def F2 : Discrete Bool ⥤ Bool := Discrete.functor (fun b : Bool => b)

def G2 (X : Discrete Bool ⥤ Type) : Bool ⥤ Type where
  obj b := {s : X.obj ⟨false⟩ ⊕ X.obj ⟨true⟩ // b = false → s.isLeft = true}
  map {b b'} f := TypeCat.ofHom fun s => ⟨s.1, fun h => s.2 (by
    have := leOfHom f
    cases b <;> cases b' <;> first | rfl | exact h | exact absurd this (by decide))⟩
  map_id b := by ext; rfl
  map_comp f g := by ext; rfl

def β2 (X : Discrete Bool ⥤ Type) : X ⟶ F2 ⋙ G2 X :=
  Discrete.natTrans (fun i => match i with
    | ⟨false⟩ => TypeCat.ofHom fun x => (⟨Sum.inl x, fun _ => rfl⟩ : (G2 X).obj false)
    | ⟨true⟩ => TypeCat.ofHom fun x => (⟨Sum.inr x, fun h => absurd h (by decide)⟩ :
        (G2 X).obj true))

theorem part2 : ∃ (C D : Type) (_ : SmallCategory C) (_ : SmallCategory D) (F : C ⥤ D),
    (∀ (X : C ⥤ Type) (c : C), Mono ((F.lanUnit.app X).app c)) ∧ ¬ F.Full := by
  refine ⟨Discrete Bool, Bool, inferInstance, inferInstance, F2, fun X c => ?_, fun hfull => ?_⟩
  · refine mono_of_factor F2 X c (G2 X) (β2 X) ?_
    rcases c with ⟨b⟩
    cases b
    · intro x y hxy
      exact Sum.inl_injective (congrArg Subtype.val hxy)
    · intro x y hxy
      exact Sum.inr_injective (congrArg Subtype.val hxy)
  · let φ : F2.obj ⟨false⟩ ⟶ F2.obj ⟨true⟩ := homOfLE (by decide)
    have := Discrete.eq_of_hom (F2.preimage φ)
    simp at this

end OMA.W272K

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_510734.main := by
  refine ⟨fun {C D} _ _ F => ⟨fun ⟨_, _⟩ X c => OMA.W272K.part1a F X c,
    fun h => OMA.W272K.part1b F h⟩, ?_, ?_⟩
  · obtain ⟨C, D, i1, i2, F, h1, h2⟩ := OMA.W272K.part2
    exact ⟨C, D, i1, i2, F, h1, h2⟩
  · obtain ⟨C, D, i1, i2, F, h1, h2⟩ := OMA.W272K.part3
    exact ⟨C, D, i1, i2, F, h1, h2⟩

