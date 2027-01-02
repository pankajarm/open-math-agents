import OMAStatements.S_mo_331602_c2
import Mathlib.RingTheory.DividedPowers.RatAlgebra
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

open OMA.S_mo_331602_c2

namespace AffineLift

private lemma cover {B : Type} [CommRing B] (I : Ideal B) (hI : IsNilpotent I)
    (D : Set B) : Ideal.span D = ⊤ ↔ Ideal.span (Ideal.Quotient.mk I '' D) = ⊤ := by
  rw [← Ideal.map_span]
  constructor
  · intro h
    rw [h,Ideal.map_top]
  · intro h
    obtain ⟨b,hb,eq⟩ := (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective).mp ((Ideal.eq_top_iff_one _).mp h)
    exact Ideal.eq_top_of_isUnit_mem _ hb
      (hI.isUnit_quotient_mk_iff.mp (eq.symm ▸ isUnit_one))

end AffineLift

theorem OMA.solution : type_of% @OMA.S_mo_331602_c2.main := by
  intro R S _ _ _
  constructor
  · intro et B _ _ I hI _ a
    let f := Algebra.FormallySmooth.lift I hI a
    have red : (Ideal.Quotient.mkₐ R I).comp f = a :=
      Algebra.FormallySmooth.comp_lift I hI a
    refine ⟨f,red,?_,?_⟩
    · intro D
      have eq : Ideal.Quotient.mk I ∘ f = a := funext (AlgHom.congr_fun red)
      simpa only [Set.image_image,← Function.comp_def,eq] using AffineLift.cover I hI (f '' D)
    · intro C _ _ J hJ _ u v g comm lift
      apply Algebra.FormallyUnramified.lift_unique J hJ
      rw [← AlgHom.comp_assoc,comm,AlgHom.comp_assoc,red,lift]
  · intro rule
    classical
    apply Algebra.FormallyEtale.iff_comp_bijective.mpr
    intro B _ _ I hi
    have hn : IsNilpotent I := ⟨2,hi⟩
    let pd : DividedPowers I := DividedPowers.OfSquareZero.dividedPowers hi
    constructor
    · intro x y h
      obtain ⟨f,_,_,nat⟩ := rule B I hn pd ((Ideal.Quotient.mkₐ R I).comp x)
      have same (z : S →ₐ[R] B)
          (hz : (Ideal.Quotient.mkₐ R I).comp z = (Ideal.Quotient.mkₐ R I).comp x) :
          f = z := nat B I hn pd (AlgHom.id R B) (AlgHom.id R (B ⧸ I)) z rfl hz
      exact (same x rfl).symm.trans (same y h.symm)
    · intro a
      obtain ⟨f,hf,_⟩ := rule B I hn pd a
      exact ⟨f,hf⟩
