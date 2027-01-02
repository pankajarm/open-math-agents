import OMAStatements.S_mo_373622_c2
import Mathlib

namespace mo_373622_c2_proof

open AlgebraicGeometry CategoryTheory

theorem L1 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [IsDomain S] [Nontrivial R]
    (f : R →+* S) (ρ : S →+* T) (hf : f.IsIntegral) (hi : Function.Injective (ρ.comp f)) :
    Function.Injective ρ := by
  algebraize [f]
  rw [RingHom.injective_iff_ker_eq_bot]
  apply Ideal.eq_bot_of_comap_eq_bot (R := R)
  change Ideal.comap f (RingHom.ker ρ) = ⊥
  rw [RingHom.comap_ker, ← RingHom.injective_iff_ker_eq_bot]
  exact hi

end mo_373622_c2_proof

open AlgebraicGeometry CategoryTheory
open mo_373622_c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_373622_c2.main := by
  have two : (∀ (M W : Scheme.{0}) (h : M ⟶ W) (U : W.Opens) (s : U.toScheme ⟶ M),
      IsIntegral M → IsAffine W → IsIntegral W → IsIntegrallyClosed Γ(W, ⊤) → IsProper h →
      (U : Set W).Nonempty → s ≫ h = U.ι → Function.Bijective h.appTop) := by
    intro M W h U s hM hW hWi hn hp hU hs
    have hint := isIntegral_appTop_of_universallyClosed h
    obtain ⟨x, hx⟩ := hU
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    have hcomp : s.appTop.hom.comp h.appTop.hom = U.ι.appTop.hom := by
      rw [← hs]; rfl
    have : Nonempty ↥(⊤ : W.Opens) := ⟨⟨x, trivial⟩⟩
    have : IsIntegral (U.toScheme) := inferInstance
    let T : W.Opens := ⊤
    have : Nonempty T := ⟨⟨x, trivial⟩⟩
    let : Algebra Γ(W, ⊤) W.functionField := (W.germToFunctionField T).hom.toAlgebra
    let g : Γ(U.toScheme, ⊤) →+* W.functionField :=
      (U.topIso.hom ≫ W.germToFunctionField U).hom
    have hg : g.comp U.ι.appTop.hom = algebraMap Γ(W, ⊤) W.functionField := by
      change (U.ι.appTop ≫ U.topIso.hom ≫ W.germToFunctionField U).hom =
        (W.germToFunctionField T).hom
      congr 1
      rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
      have e1 : ∀ (V : W.Opens) (i : V ⟶ T) (j : U ⟶ V),
          W.presheaf.map i.op ≫ W.presheaf.map j.op ≫ W.germToFunctionField U =
            W.germToFunctionField T := by
        intro V i j
        rw [← Category.assoc, ← Functor.map_comp, ← op_comp]
        exact W.presheaf.germ_res (j ≫ i) _ _
      exact e1 _ (homOfLE le_top) (eqToHom (by simp))
    have hfrac : IsFractionRing Γ(W, ⊤) W.functionField := 
      functionField_isFractionRing_of_isAffineOpen W T (isAffineOpen_top W)
    have hinjA : Function.Injective (algebraMap Γ(W, ⊤) W.functionField) :=
      IsFractionRing.injective _ _
    have hρ : (g.comp s.appTop.hom).comp h.appTop.hom = algebraMap Γ(W, ⊤) W.functionField := by
      rw [RingHom.comp_assoc, hcomp, hg]
    have hinj := L1 h.appTop.hom (g.comp s.appTop.hom) hint (by rw [hρ]; exact hinjA)
    constructor
    · have : Function.Injective ((g.comp s.appTop.hom).comp h.appTop.hom) := by
        rw [hρ]; exact hinjA
      exact Function.Injective.of_comp (f := g.comp s.appTop.hom) this
    · intro ψ
      have hψ : IsIntegral Γ(W, ⊤) ((g.comp s.appTop.hom) ψ) := by
        obtain ⟨p, hp, hp0⟩ := hint ψ
        refine ⟨p, hp, ?_⟩
        rw [← hρ, ← Polynomial.hom_eval₂, hp0, map_zero]
      obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hψ
      refine ⟨r, hinj ?_⟩
      rw [← hr, ← hρ]; rfl
  refine ⟨?_, two, ?_⟩
  · intro M W h s hM hW hp hs
    have hint := isIntegral_appTop_of_universallyClosed h
    have hcomp : s.appTop.hom.comp h.appTop.hom = RingHom.id _ := by
      have : h.appTop ≫ s.appTop = 𝟙 _ := by
        rw [← Scheme.Hom.comp_appTop, hs]; rfl
      ext x; exact congrArg (fun f => f.hom x) this
    have : Nontrivial Γ(W, ⊤) := by
      have : Nontrivial Γ(M, ⊤) := inferInstance
      exact (h.appTop.hom).domain_nontrivial
    have hinj := L1 h.appTop.hom s.appTop.hom hint (by rw [hcomp]; exact Function.injective_id)
    constructor
    · exact Function.LeftInverse.injective (g := s.appTop.hom) fun x => RingHom.congr_fun hcomp x
    · intro ψ
      exact ⟨s.appTop.hom ψ, hinj (RingHom.congr_fun hcomp _)⟩
  · intro N M h U s hM hp hU hs ψ
    have hb := two M _ h U s hM inferInstance inferInstance
      (IsIntegrallyClosed.of_equiv
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) ℂ))).symm.commRingCatIsoToRingEquiv) hp hU hs
    obtain ⟨r, hr⟩ := hb.2 ψ
    refine ⟨(Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) ℂ))).hom r, by simpa using hr.symm, ?_⟩
    intro P hP
    have := hb.1 (hr.trans hP)
    rw [this]; simp
