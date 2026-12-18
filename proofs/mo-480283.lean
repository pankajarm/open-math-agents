import OMAStatements.S_mo_480283

namespace OMA.S_mo_480283

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

private noncomputable def biprodLeftUnitor {C : Type*} [Category C] [HasZeroMorphisms C]
    [HasZeroObject C] [HasBinaryBiproducts C] (X : C) : (0 : C) ⊞ X ≅ X where
  hom := biprod.snd
  inv := biprod.inr
  hom_inv_id := by ext; simp
  inv_hom_id := by simp

private noncomputable def biprodRightUnitor {C : Type*} [Category C] [HasZeroMorphisms C]
    [HasZeroObject C] [HasBinaryBiproducts C] (X : C) : X ⊞ (0 : C) ≅ X where
  hom := biprod.fst
  inv := biprod.inl
  hom_inv_id := by ext; simp
  inv_hom_id := by simp

-- ============================================================================
-- Part 1: Homotopy Obstruction on the Real Plane
-- ============================================================================

private def shear (t : ℝ) : Plane ≃ₗ[ℝ] Plane :=
  { toFun := fun v => (v.1 + t * v.2, v.2)
    invFun := fun v => (v.1 - t * v.2, v.2)
    map_add' := fun v w => by ext; dsimp; ring; rfl
    map_smul' := fun c v => by ext; dsimp; ring; rfl
    left_inv := fun v => by ext; dsimp; ring; rfl
    right_inv := fun v => by ext; dsimp; ring; rfl }

private lemma obstruction_proof : Obstruction := by
  refine ⟨shear, ?_, ?_, ?_⟩
  · have hEq : (fun t : ℝ => (shear t).toLinearMap.toContinuousLinearMap) =
        fun t : ℝ => ContinuousLinearMap.id ℝ Plane +
          t • ((LinearMap.toContinuousLinearMap
            { toFun := fun v : Plane => (v.2, (0 : ℝ))
              map_add' := fun v w => by ext <;> simp
              map_smul' := fun c v => by ext <;> simp })) := by
      funext t
      ext <;> simp [shear]
    rw [hEq]
    fun_prop
  · ext <;> simp [shear]
  · intro W Z hW p q e he ⟨r, hr⟩
    obtain ⟨w⟩ := hW
    have h1 := hr (0, 1) w
    have hEq : e (grade (0, 1), p w) = e ((shear 1).symm (grade (shear 1 (0, 1))), q w) :=
      h1.1.trans h1.2.symm
    have hpair := he hEq
    have hv := congrArg Prod.fst hpair
    have hfst := congrArg Prod.fst hv
    simp [grade, shear] at hfst
    linarith

-- ============================================================================
-- Part 2: Universal Property Comparison (TripleLaws ↔ SplitAdditive)
-- ============================================================================

private lemma tripleLaws_iff_splitAdditive
    (C A : Type*) [Category C] [HasZeroMorphisms C] [HasZeroObject C]
    [HasBinaryBiproducts C] [AddCommGroup A] (w : Values C A) :
    TripleLaws w ↔ ∃! k : C → A, SplitAdditive k ∧
      ∀ (P N Q M : C) (f : P ⊞ N ≅ Q ⊞ M), w P N Q M f = k P - k Q := by
  constructor
  · rintro ⟨hiso, hsum, hcomp⟩
    let Z : C := 0
    have hrefl : ∀ (P N : C), w P N P N (Iso.refl (P ⊞ N)) = 0 := by
      intro P N
      have h := hcomp P N P N P N (Iso.refl (P ⊞ N)) (Iso.refl (P ⊞ N))
      rw [Iso.refl_trans] at h
      have h2 := congrArg (fun x => x - w P N P N (Iso.refl (P ⊞ N))) h
      simpa using h2
    let k : C → A := fun X => w X Z Z X (biprod.braiding X Z)
    have hk_iso : ∀ X Y : C, (X ≅ Y) → k X = k Y := by
      intro X Y a
      apply hiso X Z Z X Y Z Z Y (biprod.braiding X Z) (biprod.braiding Y Z) a (Iso.refl Z) (Iso.refl Z) a
      ext; simp
    have hk_add : ∀ X Y : C, k (X ⊞ Y) = k X + k Y := by
      intro X Y
      have hs := hsum X Z Z X Y Z Z Y (biprod.braiding X Z) (biprod.braiding Y Z)
      rw [← hs]
      symm
      apply hiso (X ⊞ Y) (Z ⊞ Z) (Z ⊞ Z) (X ⊞ Y) (X ⊞ Y) Z Z (X ⊞ Y)
        ((shuffle X Z Y Z).symm ≪≫ biprod.mapIso (biprod.braiding X Z) (biprod.braiding Y Z) ≪≫ shuffle Z X Z Y)
        (biprod.braiding (X ⊞ Y) Z)
        (Iso.refl (X ⊞ Y)) (biprodLeftUnitor Z) (biprodLeftUnitor Z) (Iso.refl (X ⊞ Y))
      ext <;> simp [shuffle, biprodLeftUnitor]
    have hw_neg : ∀ (P N R : C) (h : P ⊞ N ≅ Z ⊞ R), w P N Z R h = k P := by
      intro P N R h
      let h₀ : P ⊞ N ≅ Z ⊞ (P ⊞ N) := (biprodLeftUnitor (P ⊞ N)).symm
      have h1 : w P N Z R h = w P N Z (P ⊞ N) h₀ := by
        symm
        apply hiso P N Z (P ⊞ N) P N Z R h₀ h (Iso.refl P) (Iso.refl N) (Iso.refl Z)
          (h ≪≫ biprodLeftUnitor R)
        ext <;> simp [Z, h₀, biprodLeftUnitor]
      rw [h1]
      have hs := hsum P Z Z P Z N Z N (biprod.braiding P Z) (Iso.refl (Z ⊞ N))
      rw [hrefl Z N, add_zero] at hs
      dsimp only [k]
      rw [← hs]
      symm
      apply hiso (P ⊞ Z) (Z ⊞ N) (Z ⊞ Z) (P ⊞ N) P N Z (P ⊞ N)
        ((shuffle P Z Z N).symm ≪≫ biprod.mapIso (biprod.braiding P Z) (Iso.refl (Z ⊞ N)) ≪≫ shuffle Z P Z N)
        h₀ (biprodRightUnitor P) (biprodLeftUnitor N) (biprodLeftUnitor Z) (Iso.refl (P ⊞ N))
      ext <;> simp [Z, shuffle, h₀, biprodLeftUnitor, biprodRightUnitor]
    have hw_eq : ∀ (P N Q M : C) (f : P ⊞ N ≅ Q ⊞ M), w P N Q M f = k P - k Q := by
      intro P N Q M f
      let g : Q ⊞ M ≅ Z ⊞ (Q ⊞ M) := (biprodLeftUnitor (Q ⊞ M)).symm
      have hc := hcomp P N Q M Z (Q ⊞ M) f g
      rw [hw_neg Q M (Q ⊞ M) g, hw_neg P N (Q ⊞ M) (f ≪≫ g)] at hc
      exact eq_sub_of_add_eq hc
    refine ⟨k, ⟨⟨hk_iso, hk_add⟩, hw_eq⟩, ?_⟩
    intro k' ⟨⟨hk'_iso, hk'_add⟩, hk'_eq⟩
    funext X
    have hk'Z : k' Z = 0 := by
      have h0 : k' (Z ⊞ Z) = k' Z + k' Z := hk'_add Z Z
      have h1 : k' (Z ⊞ Z) = k' Z := hk'_iso (Z ⊞ Z) Z (biprodLeftUnitor Z)
      rw [h1] at h0
      have h2 := congrArg (fun x => x - k' Z) h0
      simpa using h2.symm
    have hX := hk'_eq X Z Z X (biprod.braiding X Z)
    rw [hk'Z, sub_zero] at hX
    exact hX.symm
  · rintro ⟨k, ⟨⟨hk_iso, hk_add⟩, hw_eq⟩, _⟩
    refine ⟨?_, ?_, ?_⟩
    · intro P N Q M P' N' Q' M' f f' a b c d _
      rw [hw_eq, hw_eq, hk_iso P P' a, hk_iso Q Q' c]
    · intro P N Q M R S T U f g
      rw [hw_eq, hw_eq, hw_eq, hk_add P R, hk_add Q T]
      abel
    · intro P N Q M R S f g
      rw [hw_eq, hw_eq, hw_eq]
      abel

end OMA.S_mo_480283

theorem OMA.solution : type_of% @OMA.S_mo_480283.main :=
  ⟨OMA.S_mo_480283.obstruction_proof, OMA.S_mo_480283.tripleLaws_iff_splitAdditive⟩
