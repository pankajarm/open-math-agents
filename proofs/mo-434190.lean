import OMAStatements.S_mo_434190
import Mathlib

namespace OMA_H_S
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra Polynomial OMA.S_mo_434190

theorem hom_ext {R : Type} [CommRing R] {C D : CurvedDGA R} (φ ψ : C.Hom D)
    (hf : φ.f = ψ.f) (hα : φ.α = ψ.α) : φ = ψ := by
  cases φ; cases ψ; subst hf; subst hα; rfl

noncomputable def endo {R : Type} [CommRing R] (B : CurvedDGA R) (b : B.A) (hb : b ∈ B.comp 1)
    (hc : ∀ a : B.A, b * a = B.parity a * b) (hd : B.d b + b * b = 0) : B.Hom B where
  f := AlgHom.id R B.A
  map_mem ha := ha
  map_parity _ := rfl
  α := b
  α_mem := hb
  map_d a := by
    simp only [AlgHom.id_apply]
    rw [hc a]; abel
  map_h := by
    simp only [AlgHom.id_apply]
    rw [add_assoc, hd, add_zero]

theorem part1 (R : Type) [CommRing R] (P : ObjectProperty (CurvedDGA R)) (B : CurvedDGA R)
    (hP : P B) (h : HasCentralFlatElement B) :
    ¬ HasInitial P.FullSubcategory ∧ IsEmpty (ModelCategory P.FullSubcategory) := by
  have key : ¬ HasInitial P.FullSubcategory := by
    intro hi
    obtain ⟨b, hb, hne, hc, hd⟩ := h
    let X : P.FullSubcategory := ⟨B, hP⟩
    let u : (⊥_ P.FullSubcategory) ⟶ X := initial.to X
    let e : X ⟶ X := ObjectProperty.homMk (endo B b hb hc hd)
    have heq : u ≫ e = u := initialIsInitial.hom_ext _ _
    have h2 := congrArg (fun m => CurvedDGA.Hom.α m.hom) heq
    change b + u.hom.α = u.hom.α at h2
    exact hne (by simpa using h2)
  refine ⟨key, ⟨fun m => key ?_⟩⟩
  infer_instance

theorem poly (R : Type) [CommRing R] [Nontrivial R] : HasCentralFlatElement (polyForms R) := by
  refine ⟨(TrivSqZeroExt.inr 1 : PF R), ?_, ?_, ?_, ?_⟩
  · change (TrivSqZeroExt.inr 1 : PF R) ∈ pfComp R 1
    simp [pfComp, pf1]
  · intro h
    have := congrArg TrivSqZeroExt.snd (show (TrivSqZeroExt.inr 1 : PF R) = 0 from h)
    simp at this
  · have H : ∀ a : PF R, (TrivSqZeroExt.inr 1 : PF R) * a = pfParity R a * (TrivSqZeroExt.inr 1 : PF R) := by
      intro a
      ext
      · simp [pfParity]
      · simp [pfParity, TrivSqZeroExt.snd_mul]
    exact H
  · change (TrivSqZeroExt.inr (Polynomial.derivative (TrivSqZeroExt.inr 1 : PF R).fst) : PF R)
      + (TrivSqZeroExt.inr 1 : PF R) * (TrivSqZeroExt.inr 1 : PF R) = 0
    simp

end OMA_H_S

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra OMA.S_mo_434190 in
theorem OMA.solution : type_of% @OMA.S_mo_434190.main := by
  refine ⟨OMA_H_S.part1, ?_, ?_⟩
  · intro R _ _
    have key : ¬ HasInitial (CurvedDGA R) := by
      intro hi
      obtain ⟨b, hb, hne, hc, hd⟩ := OMA_H_S.poly R
      let u : (⊥_ (CurvedDGA R)) ⟶ polyForms R := initial.to _
      let e : polyForms R ⟶ polyForms R := OMA_H_S.endo _ b hb hc hd
      have heq : u ≫ e = u := initialIsInitial.hom_ext _ _
      have h2 := congrArg (fun m : CurvedDGA.Hom _ _ => m.α) heq
      change b + u.α = u.α at h2
      exact hne (by simpa using h2)
    refine ⟨key, ⟨fun m => key ?_⟩⟩
    infer_instance
  · intro R _ _
    exact ⟨rfl, OMA_H_S.poly R, fun P hP => OMA_H_S.part1 R P _ hP (OMA_H_S.poly R)⟩
