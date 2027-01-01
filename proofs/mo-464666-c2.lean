import OMAStatements.S_mo_464666_c2
import Mathlib

open CategoryTheory Limits ZeroObject OMA.S_mo_464666_c2

namespace MO464666Verdier

variable {C : Type 1} [Category.{0} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The objects killed by the `n`-th iterate of `F`. -/
def ker (F : C ⥤ C) : ℕ → ObjectProperty C
  | 0 => fun X => IsZero X
  | n + 1 => (ker F n).inverseImage F

theorem isThick_zero : IsThick (fun X : C => IsZero X) := by
  have hiso : ObjectProperty.IsClosedUnderIsomorphisms (fun X : C => IsZero X) :=
    ⟨fun e h => h.of_iso e.symm⟩
  refine ⟨?_, hiso, ⟨fun r h => ?_⟩⟩
  · have h2 : ObjectProperty.IsTriangulatedClosed₂ (fun X : C => IsZero X) :=
      ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h1 h3 =>
        Pretriangulated.Triangle.isZero₂_of_isZero₁₃ T hT h1 h3
    have h0 : ObjectProperty.ContainsZero (fun X : C => IsZero X) :=
      ⟨⟨0, isZero_zero C, isZero_zero C⟩⟩
    have hs : ObjectProperty.IsStableUnderShift (fun X : C => IsZero X) ℤ :=
      ⟨fun a => ⟨fun X hX => (shiftFunctor C a).map_isZero hX⟩⟩
    exact {}
  · rw [IsZero.iff_id_eq_zero, ← r.retract, h.eq_zero_of_tgt r.i, zero_comp]

theorem isThick_inverseImage (F : C ⥤ C) [F.CommShift ℤ] [F.IsTriangulated]
    (P : ObjectProperty C) (h : IsThick P) : IsThick (P.inverseImage F) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨inferInstance, inferInstance, ⟨fun r hY => P.prop_of_retract (r.map F) hY⟩⟩

theorem isThick_ker (F : C ⥤ C) [F.CommShift ℤ] [F.IsTriangulated] (n : ℕ) :
    IsThick (ker F n) := by
  induction n with
  | zero => exact isThick_zero
  | succ n ih => exact isThick_inverseImage F _ ih

theorem isLocalizing_ker (F : C ⥤ C) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : ∀ J : Type, PreservesColimitsOfShape (Discrete J) F) (n : ℕ) :
    IsLocalizing (ker F n) := by
  refine ⟨isThick_ker F n, fun J => ?_⟩
  have := hF J
  induction n with
  | zero =>
    refine ⟨?_⟩
    rintro X ⟨p⟩
    change IsZero X
    rw [IsZero.iff_id_eq_zero]
    exact p.isColimit.hom_ext fun j => (p.prop_diag_obj j : IsZero _).eq_of_src _ _
  | succ n ih => exact inferInstanceAs (((ker F n).inverseImage F).IsClosedUnderColimitsOfShape _)

theorem ker_mono (F : C ⥤ C) [F.CommShift ℤ] [F.IsTriangulated] : Monotone (ker F) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => intro X hX; exact F.map_isZero hX
  | succ n ih => intro X hX; exact ih _ hX

/-- If the chain of kernels stops, the kernel is zero. -/
theorem ker_one_of_stop (F : C ⥤ C) [F.CommShift ℤ] [F.IsTriangulated] [F.EssSurj] (n : ℕ)
    (h : ker F (n + 1) ≤ ker F n) : ker F 1 ≤ ker F 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    refine ih fun X hX => ?_
    obtain ⟨-, hi, -⟩ := isThick_ker F n
    obtain ⟨-, hi', -⟩ := isThick_ker F (n + 1)
    have h1 : ker F (n + 1) (F.obj (F.objPreimage X)) :=
      (ker F (n + 1)).prop_of_iso (F.objObjPreimageIso X).symm hX
    exact (ker F n).prop_of_iso (F.objObjPreimageIso X) (h _ h1)

section

variable (A : ObjectProperty C) [A.IsTriangulated] (F : C ⥤ C) [F.CommShift ℤ] [F.IsTriangulated]

theorem ker_of_mem (hL : F.IsLocalization A.trW) (X : C) (hX : A X) : IsZero (F.obj X) := by
  have hw : A.trW (0 : X ⟶ 0) := by
    rw [A.trW_iff']
    exact ⟨X, 𝟙 X, 0, Pretriangulated.contractible_distinguished X, hX⟩
  have := Localization.inverts F A.trW _ hw
  exact (F.map_isZero (isZero_zero C)).of_iso (asIso (F.map (0 : X ⟶ 0)))

theorem equiv_of_zero (hL : F.IsLocalization A.trW) (h : ∀ X, A X → IsZero X) :
    F.IsEquivalence := by
  have hW : A.trW = MorphismProperty.isomorphisms C := by
    ext X Y f
    constructor
    · intro hf
      obtain ⟨Z, g, k, hT, hZ⟩ := (A.trW_iff f).mp hf
      exact (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).mp (h Z hZ)
    · intro hf
      have : IsIso f := hf
      exact A.trW_of_isIso f
  rw [hW] at hL
  have h1 : (𝟭 C).IsLocalization (MorphismProperty.isomorphisms C) :=
    Functor.IsLocalization.for_id _ le_rfl
  have h2 : Localization.Lifting (𝟭 C) (MorphismProperty.isomorphisms C) F F := ⟨F.leftUnitor⟩
  have h3 : (MorphismProperty.isomorphisms C).IsInvertedBy (𝟭 C) := fun _ _ f hf => hf
  exact Localization.isEquivalence (𝟭 C) (MorphismProperty.isomorphisms C) F
    (MorphismProperty.isomorphisms C) F F (𝟭 C) (Localization.lift (𝟭 C) h3 F)
    (Localization.fac (𝟭 C) h3 F) F.leftUnitor

theorem equiv_of_stop (hL : F.IsLocalization A.trW) (h : ∃ n, ∀ m, n ≤ m → ker F m = ker F n) :
    F.IsEquivalence := by
  obtain ⟨n, hn⟩ := h
  have : F.EssSurj := Localization.essSurj F A.trW
  exact equiv_of_zero A F hL fun X hX =>
    ker_one_of_stop F n (hn (n + 1) n.le_succ).le X (ker_of_mem A F hL X hX)

end

theorem thick_biproduct [HasFiniteBiproducts C] (P : ObjectProperty C) (hP : IsThick P) :
    ∀ (n : ℕ) (Y : Fin n → C), (∀ j, P (Y j)) → P (⨁ Y) := by
  obtain ⟨h1, h2, -⟩ := hP
  intro n Y hY
  exact P.prop_of_isLimit_fan (biproduct.isLimit Y) hY

theorem acc_of_finiteType [HasFiniteBiproducts C] (h : FiniteTypeUpToShift C) :
    ACC (IsThick (C := C)) := by
  obtain ⟨r, E, hE⟩ := h
  have key : ∀ P Q : ObjectProperty C, IsThick P → IsThick Q → (∀ i, P (E i) → Q (E i)) → P ≤ Q := by
    intro P Q hP hQ hPQ X hX
    obtain ⟨n, i, s, ⟨e⟩⟩ := hE X
    have hb := thick_biproduct Q hQ n (fun j => (shiftFunctor C (s j)).obj (E (i j)))
    obtain ⟨p1, p2, p3⟩ := hP
    obtain ⟨q1, q2, q3⟩ := hQ
    refine Q.prop_of_iso e.symm (hb fun j => ?_)
    refine Q.le_shift (s j) _ (hPQ _ ?_)
    have hj : P ((shiftFunctor C (s j)).obj (E (i j))) :=
      P.prop_of_retract ⟨biproduct.ι (fun j => (shiftFunctor C (s j)).obj (E (i j))) j,
        biproduct.π _ j, biproduct.ι_π_self _ j⟩ (P.prop_of_iso e hX)
    exact P.prop_of_iso ((shiftEquiv C (s j)).unitIso.app (E (i j))).symm (P.le_shift (-(s j)) _ hj)
  intro K hK hm
  let g : ℕ →o Set (Fin r) := ⟨fun n => {i | K n (E i)}, fun a b hab i hi => hm hab _ hi⟩
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition g
  refine ⟨n, fun m hnm => le_antisymm (key _ _ (hK m) (hK n) fun i hi => ?_) (hm hnm)⟩
  have h1 : g n = g m := hn m hnm
  have h2 : i ∈ g m := hi
  rw [← h1] at h2
  exact h2

end MO464666Verdier

theorem OMA.solution : type_of% @OMA.S_mo_464666_c2.main := by
  intro C _ _ _ _ _ _ A _ F _ _ hL
  have h2 : ACC (IsThick (C := C)) → F.IsEquivalence := fun h =>
    MO464666Verdier.equiv_of_stop A F hL
      (h _ (MO464666Verdier.isThick_ker F) (MO464666Verdier.ker_mono F))
  refine ⟨⟨fun hE X hX => ?_, MO464666Verdier.equiv_of_zero A F hL⟩, h2, fun hF h => ?_, ?_⟩
  · have h0 := MO464666Verdier.ker_of_mem A F hL X hX
    rw [IsZero.iff_id_eq_zero]
    exact F.map_injective (h0.eq_of_src _ _)
  · exact MO464666Verdier.equiv_of_stop A F hL
      (h _ (MO464666Verdier.isLocalizing_ker F hF) (MO464666Verdier.ker_mono F))
  · intro _ h
    exact h2 (MO464666Verdier.acc_of_finiteType h)
