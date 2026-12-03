import OMAStatements.S_mo_202877
import Mathlib

open CategoryTheory in
noncomputable def OMA.S288.codEq : CategoryTheory.Codiscrete ℕ ≌ SingleObj PUnit.{1} :=
  CategoryTheory.Equivalence.mk
    { obj := fun _ => SingleObj.star PUnit.{1}, map := fun _ => (1 : PUnit.{1}) }
    { obj := fun _ => (⟨0⟩ : CategoryTheory.Codiscrete ℕ), map := fun _ => ⟨⟩ }
    (CategoryTheory.Codiscrete.natIso)
    (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))

open CategoryTheory in
theorem OMA.S288.catGen_top (S : OMA.S_mo_202877.CatClass) (A : Type) [SmallCategory A]
    (hA : S A) (hinf : ¬ Finite (Σ (X : A) (Y : A), X ⟶ Y))
    (C : Type) [SmallCategory C] : OMA.S_mo_202877.CatGen S C := by
  intro V hV hS
  exact absurd (hV.finite A (hS A hA)) hinf

open CategoryTheory in
theorem OMA.S288.g_top (U : OMA.S_mo_202877.MonClass) (hU : U PUnit)
    (C : Type) [SmallCategory C] : OMA.S_mo_202877.g U C := by
  refine OMA.S288.catGen_top _ (CategoryTheory.Codiscrete ℕ) ⟨PUnit, inferInstance, hU, ⟨OMA.S288.codEq⟩⟩ ?_ C
  intro hf
  have : Finite ℕ := Finite.of_injective
    (fun n : ℕ => (⟨⟨n⟩, ⟨n⟩, ⟨⟩⟩ : Σ (X : CategoryTheory.Codiscrete ℕ) (Y : CategoryTheory.Codiscrete ℕ), X ⟶ Y))
    (by intro a b h; simpa using congrArg (fun s => s.1.as) h)
  exact not_finite ℕ

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_202877.main := by
  intro V W hV hW
  funext C inst
  apply propext
  constructor
  · intro _
    let F : CategoryTheory.Discrete PUnit ⥤ Cat.{0, 0} :=
      (Functor.const _).obj (Cat.of (CategoryTheory.Codiscrete ℕ))
    refine OMA.S288.catGen_top _ (Grothendieck F)
      ⟨CategoryTheory.Discrete PUnit, inferInstance, F,
        OMA.S288.g_top W hW.unit _, fun c => OMA.S288.g_top V hV.unit _, ⟨CategoryTheory.Equivalence.refl⟩⟩ ?_ C
    intro hf
    have : Finite ℕ := Finite.of_injective
      (fun n : ℕ => (⟨⟨⟨PUnit.unit⟩, (⟨n⟩ : CategoryTheory.Codiscrete ℕ)⟩, ⟨⟨PUnit.unit⟩, (⟨n⟩ : CategoryTheory.Codiscrete ℕ)⟩, 𝟙 _⟩ :
        Σ (X : Grothendieck F) (Y : Grothendieck F), X ⟶ Y))
      (by intro a b h; simpa using congrArg (fun s => (s.1.fiber : CategoryTheory.Codiscrete ℕ).as) h)
    exact not_finite ℕ
  · intro _
    exact OMA.S288.g_top _ (fun V' h _ => h.unit) C
