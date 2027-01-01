import OMAStatements.S_mo_510143_c2
import Mathlib

namespace MO510143Proof

open CategoryTheory AlgebraicGeometry Polynomial

/-- Evaluation at `a` as a morphism `ℤ[X] ⟶ A`. -/
noncomputable def ev (A : CommRingCat.{0}) (a : A) : CommRingCat.of (Polynomial ℤ) ⟶ A :=
  CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom A) a)

theorem ev_X (A : CommRingCat.{0}) (a : A) : (ev A a).hom X = a := by
  simp [ev]

theorem hom_ext_X {A : CommRingCat.{0}} (g₁ g₂ : CommRingCat.of (Polynomial ℤ) ⟶ A)
    (h : g₁.hom X = g₂.hom X) : g₁ = g₂ := by
  ext1
  exact Polynomial.ringHom_ext (fun n => by simp) h

theorem detector : IsDetector (CommRingCat.of (Polynomial ℤ)) := by
  rw [isDetector_def]
  intro A B f hf
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro a₁ a₂ h
    obtain ⟨h', _, huniq⟩ := hf (ev A a₁ ≫ f)
    have h1 := huniq (ev A a₁) rfl
    have h2 := huniq (ev A a₂) (by
      apply hom_ext_X
      simp only [CommRingCat.hom_comp, RingHom.comp_apply]
      rw [ev_X, ev_X]
      exact h.symm)
    rw [← ev_X A a₁, ← ev_X A a₂, h1, h2]
  · intro b
    obtain ⟨h', hh', _⟩ := hf (ev B b)
    refine ⟨h'.hom X, ?_⟩
    have := congrArg (fun g : CommRingCat.of (Polynomial ℤ) ⟶ B => g.hom X) hh'
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    rw [ev_X] at this
    exact this

theorem wp : WellPowered.{0} CommRingCat.{0} :=
  wellPowered_of_isDetector _ detector

end MO510143Proof

theorem OMA.solution : type_of% @OMA.S_mo_510143_c2.main := by
  have := MO510143Proof.wp
  refine ⟨MO510143Proof.wp, ?_⟩
  let e : AlgebraicGeometry.AffineScheme.{0}ᵒᵖ ≌ CommRingCat.{0} :=
    AlgebraicGeometry.AffineScheme.equivCommRingCat.op.trans
      (CategoryTheory.opOpEquivalence CommRingCat.{0})
  exact (CategoryTheory.wellPowered_congr.{0} e).mpr this
