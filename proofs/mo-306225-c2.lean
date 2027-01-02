import OMAStatements.S_mo_306225_c2
import Mathlib

namespace GenUnbounded
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated OMA.S_mo_306225_c2

universe w v u

lemma thick_orth {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (T X : D)
    (h : ∀ (i : ℤ) (f : T⟦i⟧ ⟶ X), f = 0) (Y : D) (hY : Thick T Y) : ∀ (i : ℤ) (f : Y⟦i⟧ ⟶ X), f = 0 := by
  induction hY with
  | self => exact h
  | shift Y n _ ih =>
    intro i f
    have := ih (n + i) ((shiftFunctorAdd D n i).hom.app Y ≫ f)
    exact (cancel_epi ((shiftFunctorAdd D n i).hom.app Y)).1 (by rw [this, comp_zero])
  | ext S hS _ _ ih1 ih3 =>
    intro i f
    have hS' := Triangle.shift_distinguished S hS i
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hS' f (ih1 i _)
    have h3 : g = 0 := ih3 i g
    rw [hg, h3]
    exact comp_zero
  | retract Y Z a r har _ ih =>
    intro i f
    have h1 := ih i (r⟦i⟧' ≫ f)
    have h2 : (a⟦i⟧' ≫ r⟦i⟧') ≫ f = f := by
      rw [← Functor.map_comp, har, CategoryTheory.Functor.map_id]
      exact Category.id_comp f
    rw [← h2, Category.assoc, h1, comp_zero]

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

open DerivedCategory

lemma cyc_zero (K : CochainComplex A ℤ) (n : ℤ) (M : A)
    (h : ∀ f : (singleFunctor A n).obj M ⟶ Q.obj K, f = 0) (φ : M ⟶ K.cycles n) : φ ≫ K.homologyπ n = 0 := by
  have hd : ∀ k, (ComplexShape.up ℤ).Rel n k → (φ ≫ K.iCycles n) ≫ K.d n k = 0 := by
    intro k _; simp
  let ψ : (HomologicalComplex.single A (ComplexShape.up ℤ) n).obj M ⟶ K :=
    HomologicalComplex.mkHomFromSingle (φ ≫ K.iCycles n) hd
  have h1 : Q.map ψ = 0 := h (Q.map ψ)
  have h2 : HomologicalComplex.homologyMap ψ n = 0 := by
    have e := (homologyFunctorFactors A n).hom.naturality ψ
    have h3 : (Q ⋙ homologyFunctor A n).map ψ = 0 := by
      rw [Functor.comp_map, h1, Functor.map_zero]
    rw [h3, zero_comp] at e
    have e' : (homologyFunctorFactors A n).hom.app _ ≫ HomologicalComplex.homologyMap ψ n = 0 := e.symm
    exact (cancel_epi ((homologyFunctorFactors A n).hom.app _)).1 (e'.trans comp_zero.symm)
  have h4 := HomologicalComplex.homologyπ_naturality ψ n
  rw [h2, comp_zero] at h4
  have h5 : HomologicalComplex.cyclesMap ψ n =
      (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) n M).hom ≫ φ := by
    rw [← cancel_mono (K.iCycles n)]
    rw [HomologicalComplex.cyclesMap_i, HomologicalComplex.singleObjCyclesSelfIso_hom]
    simp only [ψ, HomologicalComplex.mkHomFromSingle_f, Category.assoc]
  rw [h5, Category.assoc] at h4
  exact (cancel_epi (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) n M).hom).1
    (by rw [← h4, comp_zero])

lemma gen (T : DerivedCategory A) (G : ObjectProperty A) (hG : G.IsSeparating)
    (hT : ∀ M : A, G M → Thick T ((singleFunctor A 0).obj M)) : Generates T := by
  intro X hX
  obtain ⟨K, ⟨e⟩⟩ : ∃ K, Nonempty (Q.obj K ≅ X) := ⟨Q.objPreimage X, ⟨Q.objObjPreimageIso X⟩⟩
  have hK : ∀ (i : ℤ) (f : T⟦i⟧ ⟶ Q.obj K), f = 0 := by
    intro i f
    exact (cancel_mono e.hom).1 (by rw [hX i (f ≫ e.hom), zero_comp])
  have h1 : ∀ n, IsZero (K.homology n) := by
    intro n
    have hπ : K.homologyπ n = 0 := by
      refine (Preadditive.isSeparating_iff G).1 hG _ fun M hM φ => cyc_zero K n M ?_ φ
      intro f
      have h2 := thick_orth T _ hK _ (hT M hM) (-n)
      have i1 := ((singleFunctors A).shiftIso (-n) n 0 (by omega)).app M
      have h3 := h2 (i1.hom ≫ f)
      exact (cancel_epi i1.hom).1 (by rw [h3, comp_zero])
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (K.homologyπ n), hπ, zero_comp, zero_comp]
  have h2 : IsZero (Q.obj K) := by
    have : IsIso (0 : Q.obj K ⟶ Q.obj K) := by
      rw [isIso_iff]
      intro n
      have hz : IsZero ((homologyFunctor A n).obj (Q.obj K)) :=
        (h1 n).of_iso ((homologyFunctorFactors A n).app K)
      exact ⟨0, hz.eq_of_src _ _, hz.eq_of_src _ _⟩
    rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : Q.obj K ⟶ Q.obj K), zero_comp]
  exact h2.of_iso e.symm

end GenUnbounded

theorem OMA.solution : type_of% @OMA.S_mo_306225_c2.main := by
  intro A _ _ _ T
  refine ⟨fun G hG hT => GenUnbounded.gen T G hG hT, fun hT => GenUnbounded.gen T ⊤ ?_ fun M _ => hT M⟩
  intro X Y f g h
  simpa using h X trivial (CategoryTheory.CategoryStruct.id X)
