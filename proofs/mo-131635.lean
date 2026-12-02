import OMAStatements.S_mo_131635
import Mathlib

namespace OMA.W288

open CategoryTheory CategoryTheory.Limits OMA.S_mo_131635

universe u v

variable {C : Type u} [Category.{v} C]

def nf {A B : C} (c : Contracted A B) : Diagram A B :=
  ⟨c.ends, c.ends.Z, c.ends.Z, c.left, 𝟙 _, c.right, 𝟙 _⟩

theorem contract_nf {A B : C} (c : Contracted A B) : (nf c).contract = c := by
  cases c
  simp [nf, Diagram.contract]

theorem mk_eq_nf {A B : C} (d : Diagram A B) :
    Quot.mk (Slide A B) d = Quot.mk (Slide A B) (nf d.contract) := by
  obtain ⟨o, X, Y, p, q, r, s⟩ := d
  have h1 : Quot.mk (Slide A B) ⟨o, X, Y, p, q, r, s⟩ =
      Quot.mk (Slide A B) ⟨o, o.Z, Y, p ≫ q, 𝟙 _, r, s⟩ := by
    have := Quot.sound (Slide.left (A := A) (B := B) (o := o) p q (𝟙 _) r s)
    simpa using this
  have h2 : Quot.mk (Slide A B) ⟨o, o.Z, Y, p ≫ q, 𝟙 _, r, s⟩ =
      Quot.mk (Slide A B) ⟨o, o.Z, o.Z, p ≫ q, 𝟙 _, r ≫ s, 𝟙 _⟩ := by
    have := Quot.sound (Slide.right (A := A) (B := B) (o := o) (p ≫ q) (𝟙 _) r s (𝟙 _))
    simpa using this
  rw [h1, h2]
  rfl

theorem slide_contract {A B : C} (d d' : Diagram A B) (h : Slide A B d d') :
    d.contract = d'.contract := by
  cases h <;> simp [Diagram.contract]

end OMA.W288

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_131635.main := by
  intro C _ _
  refine ⟨fun A B =>
    { toFun := Quot.lift OMA.S_mo_131635.Diagram.contract (OMA.W288.slide_contract)
      invFun := fun c => Quot.mk _ (OMA.W288.nf c)
      left_inv := by
        intro x
        induction x using Quot.ind with
        | mk d => exact (OMA.W288.mk_eq_nf d).symm
      right_inv := fun c => OMA.W288.contract_nf c }, fun A B d => rfl, ?_⟩
  intro A A' B B' a b d
  simp [OMA.S_mo_131635.Diagram.contract, OMA.S_mo_131635.Diagram.postcompose,
    OMA.S_mo_131635.Contracted.pullbackSpan, OMA.S_mo_131635.Span.postcompose]
