import OMAStatements.S_mo_492716
import Mathlib

namespace OMA.W3009

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

lemma pushoutQuot {P L : Type u} [CommRing P] [CommRing L] {σ : Type} (g : P →+* L)
    (I : Ideal (MvPolynomial σ P)) (J : Ideal (MvPolynomial σ L))
    (h : Ideal.map (MvPolynomial.map g) I = J) :
    IsPushout (CommRingCat.ofHom ((Ideal.Quotient.mk I).comp MvPolynomial.C))
      (CommRingCat.ofHom g)
      (CommRingCat.ofHom (Ideal.quotientMap J (MvPolynomial.map g)
        (Ideal.map_le_iff_le_comap.mp h.le)))
      (CommRingCat.ofHom ((Ideal.Quotient.mk J).comp MvPolynomial.C)) := by
  have qm : ∀ x, Ideal.quotientMap J (MvPolynomial.map g) (Ideal.map_le_iff_le_comap.mp h.le)
      (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J (MvPolynomial.map g x) := fun x => by
    rw [Ideal.quotientMap_mk]
  have w : CommRingCat.ofHom ((Ideal.Quotient.mk I).comp MvPolynomial.C) ≫
      CommRingCat.ofHom (Ideal.quotientMap J (MvPolynomial.map g)
        (Ideal.map_le_iff_le_comap.mp h.le)) =
      CommRingCat.ofHom g ≫ CommRingCat.ofHom ((Ideal.Quotient.mk J).comp MvPolynomial.C) := by
    ext p
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply]
    rw [qm, MvPolynomial.map_C]
  let Φ : ∀ s : PushoutCocone (CommRingCat.ofHom ((Ideal.Quotient.mk I).comp MvPolynomial.C))
      (CommRingCat.ofHom g), MvPolynomial σ L →+* s.pt := fun s =>
    MvPolynomial.eval₂Hom s.inr.hom (fun v => s.inl.hom (Ideal.Quotient.mk I (MvPolynomial.X v)))
  have key : ∀ s, ∀ x, Φ s (MvPolynomial.map g x) = s.inl.hom (Ideal.Quotient.mk I x) := by
    intro s x
    have e : (Φ s).comp (MvPolynomial.map g) = s.inl.hom.comp (Ideal.Quotient.mk I) := by
      apply MvPolynomial.ringHom_ext
      · intro p
        have hc := congrArg (fun φ => φ.hom p) s.condition
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
          Function.comp_apply] at hc
        simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_C, Φ,
          MvPolynomial.eval₂Hom_C]
        exact hc.symm
      · intro v
        simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_X, Φ,
          MvPolynomial.eval₂Hom_X']
    exact RingHom.congr_fun e x
  have hJ : ∀ s, ∀ x ∈ J, Φ s x = 0 := by
    intro s x hx
    rw [← h] at hx
    have hle : Ideal.map (MvPolynomial.map g) I ≤ RingHom.ker (Φ s) := by
      rw [Ideal.map_le_iff_le_comap]
      intro y hy
      rw [Ideal.mem_comap, RingHom.mem_ker, key, Ideal.Quotient.eq_zero_iff_mem.mpr hy, map_zero]
    exact hle hx
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk w
    (fun s => CommRingCat.ofHom (Ideal.Quotient.lift J (Φ s) (hJ s))) ?_ ?_ ?_)
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply]
    rw [qm, Ideal.Quotient.lift_mk, key]
  · intro s
    ext l
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply]
    rw [Ideal.Quotient.lift_mk]
    simp [Φ]
  · intro s m hm1 hm2
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [CommRingCat.hom_ofHom]
    rw [Ideal.Quotient.lift_mk]
    have e : m.hom.comp (Ideal.Quotient.mk J) = Φ s := by
      apply MvPolynomial.ringHom_ext
      · intro l
        have hc := congrArg (fun φ => φ.hom l) hm2
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
          Function.comp_apply] at hc
        simp only [RingHom.coe_comp, Function.comp_apply, Φ, MvPolynomial.eval₂Hom_C]
        exact hc
      · intro v
        have hc := congrArg (fun φ => φ.hom (Ideal.Quotient.mk I (MvPolynomial.X v))) hm1
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
          Function.comp_apply] at hc
        rw [qm, MvPolynomial.map_X] at hc
        simp only [RingHom.coe_comp, Function.comp_apply, Φ, MvPolynomial.eval₂Hom_X']
        exact hc
    exact RingHom.congr_fun e x

open OMA.S_mo_492716 in
theorem aux : type_of% @OMA.S_mo_492716.main.{u} := by
  intro k L _ _ f r m N q b a i I J g s
  have hd : (MvPolynomial.map g).comp (dehom (A := Parameters k N q) MvPolynomial.C i) =
      dehom f i := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [dehom, g, pointMap]
    · intro j
      simp only [dehom, RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_X']
      split_ifs <;> simp
  have hd' : ∀ x, s (dehom (A := Parameters k N q) MvPolynomial.C i x) = dehom f i x :=
    fun x => RingHom.congr_fun hd x
  have h : Ideal.map s I = J := by
    simp only [I, J, universalIdeal, graphIdeal]
    rw [Ideal.map_span, ← Set.range_comp]
    congr 2
    funext j
    simp only [Function.comp_apply]
    rw [map_add, map_sum, hd']
    congr 1
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [map_mul, hd']
    simp [s, g, pointMap]
  exact ⟨h, isPullback_SpecMap_of_isPushout _ _ _ _ (pushoutQuot g I J h)⟩

end OMA.W3009

theorem OMA.solution : type_of% @OMA.S_mo_492716.main := OMA.W3009.aux
