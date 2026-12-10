import OMAStatements.S_mo_62724
import Mathlib

namespace OMA.W265D
open Polynomial Classical

variable {L : Type*} [Field L] (H : Subgroup (L ≃+* L))

theorem orbit_finite (hc : OMA.S_mo_62724.PointwiseCompact L H) (x : L) :
    (Set.range fun g : H => (g : L ≃+* L) x).Finite := by
  let _ : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  have h2 : IsCompact ((fun f : L → L => f x) '' Set.range fun g : H => (g.val : L → L)) :=
    IsCompact.image hc (continuous_apply x)
  have h3 := h2.finite_of_discrete
  convert h3 using 1
  ext y; simp

theorem mem_K (z : L) (hz : ∀ h : H, (h : L ≃+* L) z = z) : z ∈ FixedPoints.subfield H L :=
  fun h => hz h

noncomputable def orbPoly (hc : OMA.S_mo_62724.PointwiseCompact L H) (x : L) : L[X] :=
  ∏ y ∈ (orbit_finite H hc x).toFinset, (X - C y)

theorem orbPoly_map (hc : OMA.S_mo_62724.PointwiseCompact L H) (x : L) (h : H) :
    (orbPoly H hc x).map ((h : L ≃+* L) : L →+* L) = orbPoly H hc x := by
  unfold orbPoly
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  have hinj : Function.Injective ((h : L ≃+* L) : L → L) := (h : L ≃+* L).injective
  have := Finset.prod_image (s := (orbit_finite H hc x).toFinset) (g := (h : L ≃+* L))
    (f := fun y => X - C y) (fun a _ b _ hab => hinj hab)
  simp only [RingHom.coe_coe] at this ⊢
  rw [← this]
  congr 1
  ext y
  simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨h * g, rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨((h⁻¹ * g : H) : L ≃+* L) x, ⟨h⁻¹ * g, rfl⟩, ?_⟩
    show (h : L ≃+* L) ((((h : L ≃+* L))⁻¹ * (g : L ≃+* L)) x) = _
    exact (h : L ≃+* L).apply_symm_apply _


theorem orbPoly_sep (hc : OMA.S_mo_62724.PointwiseCompact L H) (x : L) :
    (orbPoly H hc x).Separable :=
  (separable_prod_X_sub_C_iff' (f := id)).2 (fun _ _ _ _ h => h)

theorem orbPoly_splits (hc : OMA.S_mo_62724.PointwiseCompact L H) (x : L) :
    (orbPoly H hc x).Splits :=
  Splits.prod fun _ _ => Splits.X_sub_C _

theorem orbPoly_ne (hc : OMA.S_mo_62724.PointwiseCompact L H) (x : L) :
    orbPoly H hc x ≠ 0 :=
  (orbPoly_sep H hc x).ne_zero

theorem orbPoly_root (hc : OMA.S_mo_62724.PointwiseCompact L H) (x : L) :
    (orbPoly H hc x).eval x = 0 := by
  unfold orbPoly
  rw [eval_prod]
  apply Finset.prod_eq_zero (i := x)
  · simp only [Set.Finite.mem_toFinset, Set.mem_range]
    exact ⟨1, rfl⟩
  · simp

theorem exists_q (hc : OMA.S_mo_62724.PointwiseCompact L H) (x : L) :
    ∃ q : (FixedPoints.subfield H L)[X],
      q.map (algebraMap (FixedPoints.subfield H L) L) = orbPoly H hc x := by
  have : orbPoly H hc x ∈ lifts (algebraMap (FixedPoints.subfield H L) L) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    refine ⟨⟨(orbPoly H hc x).coeff n, mem_K H _ fun h => ?_⟩, rfl⟩
    have := congrArg (fun r => r.coeff n) (orbPoly_map H hc x h)
    simpa [coeff_map] using this
  obtain ⟨q, hq⟩ := this
  exact ⟨q, hq⟩

theorem isGal (hc : OMA.S_mo_62724.PointwiseCompact L H) :
    IsGalois (FixedPoints.subfield H L) L := by
  have key : ∀ x : L, ∃ q : (FixedPoints.subfield H L)[X], q ≠ 0 ∧ q.Separable ∧
      Polynomial.aeval x q = 0 ∧
      (q.map (algebraMap (FixedPoints.subfield H L) L)).Splits := by
    intro x
    obtain ⟨q, hq⟩ := exists_q H hc x
    refine ⟨q, ?_, ?_, ?_, ?_⟩
    · rintro rfl; exact orbPoly_ne H hc x (by rw [← hq, Polynomial.map_zero])
    · exact (separable_map (algebraMap (FixedPoints.subfield H L) L)).1 (hq ▸ orbPoly_sep H hc x)
    · rw [aeval_def, eval₂_eq_eval_map, hq]; exact orbPoly_root H hc x
    · rw [hq]; exact orbPoly_splits H hc x
  have hint : ∀ x : L, IsIntegral (FixedPoints.subfield H L) x := fun x => by
    obtain ⟨q, hq0, -, hqx, -⟩ := key x
    exact (IsAlgebraic.isIntegral ⟨q, hq0, hqx⟩)
  have hsep : Algebra.IsSeparable (FixedPoints.subfield H L) L := ⟨fun x => by
    obtain ⟨q, hq0, hqs, hqx, -⟩ := key x
    exact hqs.of_dvd (minpoly.dvd _ x hqx)⟩
  have hnorm : Normal (FixedPoints.subfield H L) L := by
    refine { isAlgebraic := fun x => (hint x).isAlgebraic, splits' := fun x => ?_ }
    obtain ⟨q, hq0, hqs, hqx, hqsp⟩ := key x
    exact hqsp.of_dvd (Polynomial.map_ne_zero hq0)
      (Polynomial.map_dvd _ (minpoly.dvd _ x hqx))
  exact IsGalois.mk


def Hp : Subgroup ((L ≃ₐ[FixedPoints.subfield H L] L)) where
  carrier := {g | g.toRingEquiv ∈ H}
  mul_mem' ha hb := H.mul_mem ha hb
  one_mem' := H.one_mem
  inv_mem' ha := H.inv_mem ha

theorem cont (hG : IsGalois (FixedPoints.subfield H L) L) :
    letI : TopologicalSpace L := ⊥
    Continuous (fun g : (L ≃ₐ[FixedPoints.subfield H L] L) => (g : L → L)) := by
  let _ : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  refine continuous_pi fun x => ?_
  rw [continuous_discrete_rng]
  intro b
  by_cases hb : ∃ g0 : (L ≃ₐ[FixedPoints.subfield H L] L), g0 x = b
  · obtain ⟨g0, hg0⟩ := hb
    have ho := stabilizer_isOpen_of_isIntegral (K := FixedPoints.subfield H L) x
    have hc2 : Continuous (fun g : (L ≃ₐ[FixedPoints.subfield H L] L) => g0⁻¹ * g) :=
      continuous_const.mul continuous_id
    convert ho.preimage hc2 using 1
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
      MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, AlgEquiv.mul_apply]
    rw [← hg0]
    constructor
    · intro h; rw [h]; exact g0.symm_apply_apply x
    · intro h
      have := congrArg g0 h
      exact (g0.apply_symm_apply (g x)).symm.trans this
  · convert isOpen_empty
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    exact fun h => hb ⟨g, h⟩

theorem closedHp (hc : OMA.S_mo_62724.PointwiseCompact L H)
    (hG : IsGalois (FixedPoints.subfield H L) L) : IsClosed ((Hp H : Subgroup (L ≃ₐ[FixedPoints.subfield H L] L)) :
      Set (L ≃ₐ[FixedPoints.subfield H L] L)) := by
  let _ : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  have h1 : IsClosed (Set.range fun g : H => (g.val : L → L)) := IsCompact.isClosed hc
  convert h1.preimage (cont H hG) using 1
  ext g
  simp only [Set.mem_preimage, Set.mem_range, SetLike.mem_coe]
  constructor
  · intro hg; exact ⟨⟨g.toRingEquiv, hg⟩, rfl⟩
  · rintro ⟨h, hh⟩
    have : g.toRingEquiv = h.val := by
      ext z; exact (congrFun hh z).symm
    show g.toRingEquiv ∈ H
    rw [this]; exact h.2

theorem allIn (hc : OMA.S_mo_62724.PointwiseCompact L H)
    (hG : IsGalois (FixedPoints.subfield H L) L) (g : L ≃ₐ[FixedPoints.subfield H L] L) :
    g.toRingEquiv ∈ H := by
  have := InfiniteGalois.fixingSubgroup_fixedField ⟨Hp H, closedHp H hc hG⟩
  have hg : g ∈ (IntermediateField.fixedField (Hp H)).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    rw [IntermediateField.mem_fixedField_iff] at hz
    have hzK : z ∈ FixedPoints.subfield H L := by
      intro h
      let gh : L ≃ₐ[FixedPoints.subfield H L] L :=
        AlgEquiv.ofRingEquiv (f := h.val) (fun k => k.2 h)
      exact hz gh h.2
    exact g.commutes ⟨z, hzK⟩
  rw [this] at hg
  exact hg

end OMA.W265D

theorem OMA.solution : type_of% @OMA.S_mo_62724.main := by
  intro L _ H hc
  have hG := OMA.W265D.isGal H hc
  refine ⟨hG, OMA.W265D.allIn H hc hG, ⟨InfiniteGalois.IntermediateFieldEquivClosedSubgroup⟩⟩
