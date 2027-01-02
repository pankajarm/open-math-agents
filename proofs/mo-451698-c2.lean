import OMAStatements.S_mo_451698_c2
import Mathlib.Algebra.Field.Defs
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Triangulated.Functor

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open OMA.S_mo_451698_c2

theorem OMA.solution : type_of% @OMA.S_mo_451698_c2.main := by
  intro k _ X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ L R _ _ _ _ adj τ sq serre stable
    hfamily schur scalar E F hE hF hne i δ hd
  have zeroEF (u : E ⟶ F) : u = 0 := by
    by_contra hu
    have := schur E F hE hF u hu
    exact hne ⟨asIso u⟩
  have h23 : adj.counit.app E ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hd
  have h31 : δ ≫ i⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hd
  -- Contravariance gives Hom(E,F) at the start of the sequence.
  have monoMate : Function.Injective (restrictMate adj E F i) := by
    apply (injective_iff_map_eq_zero _).2
    intro g hg
    obtain ⟨u, hu⟩ : ∃ u : E ⟶ F,
        (adj.homEquiv (R.obj E) F).symm g = adj.counit.app E ≫ u :=
      Triangle.yoneda_exact₂ _ hd ((adj.homEquiv (R.obj E) F).symm g) hg
    apply (adj.homEquiv (R.obj E) F).symm.injective
    rw [Adjunction.homAddEquiv_symm_zero, hu, zeroEF u, comp_zero]
  -- Rotating twice introduces the minus sign on the shifted first arrow.
  have exactHom (f : τ.obj E ⟶ F) :
      alpha δ F f = 0 ↔ ∃ g, restrictMate adj E F i g = f := by
    constructor
    · intro hf
      obtain ⟨v, hv⟩ : ∃ v : (L.obj (R.obj E))⟦(1 : ℤ)⟧ ⟶ F⟦(1 : ℤ)⟧,
          f⟦(1 : ℤ)⟧' = (-(i⟦(1 : ℤ)⟧')) ≫ v :=
        Triangle.yoneda_exact₂ _ (rot_of_distTriang _ (rot_of_distTriang _ hd))
          (f⟦(1 : ℤ)⟧') hf
      obtain ⟨u, hu⟩ : ∃ u : L.obj (R.obj E) ⟶ F, u⟦(1 : ℤ)⟧' = -v :=
        (shiftFunctor Y (1 : ℤ)).map_surjective _
      refine ⟨adj.homEquiv (R.obj E) F u, ?_⟩
      change i ≫ (adj.homEquiv _ _).symm (adj.homEquiv _ _ u) = f
      rw [Equiv.symm_apply_apply]
      apply (shiftFunctor Y (1 : ℤ)).map_injective
      rw [Functor.map_comp, hu, hv, Preadditive.neg_comp, Preadditive.comp_neg]
    · rintro ⟨g, rfl⟩
      change δ ≫ (i ≫ (adj.homEquiv (R.obj E) F).symm g)⟦(1 : ℤ)⟧' = 0
      rw [Functor.map_comp, ← Category.assoc, h31, zero_comp]
  -- Under adjunction R(x) corresponds to the composite of the counit with x.
  have projZero (B : Y) (x : E ⟶ B⟦(1 : ℤ)⟧) :
      projectExt R E B x = 0 ↔ adj.counit.app E ≫ x = 0 := by
    have hx : (adj.homEquiv (R.obj E) (B⟦(1 : ℤ)⟧)).symm (R.map x) =
        adj.counit.app E ≫ x := adj.counit.naturality x
    calc
      _ ↔ R.map x = 0 := by
        rw [← cancel_mono ((R.commShiftIso (1 : ℤ)).hom.app B)
          (g := R.map x) (h := 0), zero_comp]
        rfl
      _ ↔ _ := by
        rw [← (adj.homEquiv (R.obj E) (B⟦(1 : ℤ)⟧)).symm.injective.eq_iff
          (a := R.map x) (b := 0), hx, Adjunction.homAddEquiv_symm_zero]
  have exactExt (x : E ⟶ F⟦(1 : ℤ)⟧) :
      projectExt R E F x = 0 ↔ ∃ f, alpha δ F f = x := by
    rw [projZero]
    constructor
    · intro hx
      obtain ⟨v, hv⟩ := Triangle.yoneda_exact₃ _ hd x hx
      obtain ⟨f, hf⟩ : ∃ f : τ.obj E ⟶ F, f⟦(1 : ℤ)⟧' = v :=
        (shiftFunctor Y (1 : ℤ)).map_surjective _
      refine ⟨f, ?_⟩
      change δ ≫ f⟦(1 : ℤ)⟧' = x
      rw [hf]
      exact hv.symm
    · rintro ⟨f, rfl⟩
      change adj.counit.app E ≫ δ ≫ f⟦(1 : ℤ)⟧' = 0
      rw [← Category.assoc, h23, zero_comp]
  refine ⟨monoMate, exactHom, exactExt, ?_, ?_, ?_⟩
  · exact exists_iso_binaryBiproduct_of_distTriang _ (R.map_distinguished _ hd)
      ((projZero (τ.obj E) δ).2 h23)
  · intro off
    have z (f : τ.obj E ⟶ F) : f = 0 := by
      by_contra hf
      have := schur _ _ (hfamily E hE).2 hF f hf
      exact off ⟨(sq.app E).symm ≪≫ τ.mapIso (asIso f)⟩
    constructor
    · intro g
      exact monoMate ((z _).trans (map_zero _).symm)
    · apply (injective_iff_map_eq_zero _).2
      intro x hx
      obtain ⟨f, rfl⟩ := (exactExt x).1 hx
      rw [z f, map_zero]
  intro e
  have single (x : E ⟶ F⟦(1 : ℤ)⟧) :
      projectExt R E F x = 0 ↔ ∃ c : k, x = c • alpha δ F e.hom := by
    rw [exactExt]
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨c, hc⟩ := scalar F hF (e.inv ≫ f)
      have hf : f = c • e.hom := by
        simpa using congrArg (fun a : F ⟶ F => e.hom ≫ a) hc
      refine ⟨c, ?_⟩
      change δ ≫ f⟦(1 : ℤ)⟧' = c • (δ ≫ e.hom⟦(1 : ℤ)⟧')
      rw [hf, Functor.map_smul, Linear.comp_smul]
    · rintro ⟨c, rfl⟩
      refine ⟨c • e.hom, ?_⟩
      change δ ≫ (c • e.hom)⟦(1 : ℤ)⟧' = c • (δ ≫ e.hom⟦(1 : ℤ)⟧')
      rw [Functor.map_smul, Linear.comp_smul]
  have detects (f : τ.obj E ⟶ F) [IsIso f] : alpha δ F f = 0 ↔ δ = 0 := by
    change δ ≫ f⟦(1 : ℤ)⟧' = 0 ↔ δ = 0
    rw [← cancel_mono (f⟦(1 : ℤ)⟧') (g := δ) (h := 0), zero_comp]
  refine ⟨single, ?_, ?_, ?_, ?_⟩
  · apply not_congr
    rw [detects]
    constructor
    · intro h
      obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ _ hd (𝟙 E)
        (by change 𝟙 E ≫ δ = 0; rw [h, comp_zero])
      exact ⟨s, hs.symm⟩
    · rintro ⟨s, hs⟩
      calc
        δ = (s ≫ adj.counit.app E) ≫ δ := by rw [hs, Category.id_comp]
        _ = 0 := by rw [Category.assoc, h23, comp_zero]
  · apply not_congr
    rw [injective_iff_map_eq_zero]
    constructor
    · intro h x hx
      obtain ⟨c, rfl⟩ := (single x).1 hx
      rw [h, smul_zero]
    · intro h
      exact h _ ((exactExt _).2 ⟨e.hom, rfl⟩)
  · constructor
    · intro h g
      apply monoMate
      rw [map_zero]
      by_contra hg
      have := schur _ _ (hfamily E hE).2 hF _ hg
      apply h
      apply (detects e.hom).2
      exact (detects _).1 ((exactHom _).2 ⟨g, rfl⟩)
    · intro zero h
      obtain ⟨g, hg⟩ := (exactHom _).1 h
      rw [zero g, map_zero] at hg
      apply (hfamily F hF).1
      rw [← e.inv_hom_id, ← hg, comp_zero]
  · constructor
    · intro h
      by_contra none
      apply h
      apply (serre E (F⟦(1 : ℤ)⟧)).injective
      rw [map_zero]
      apply LinearMap.ext
      intro v
      obtain ⟨b, rfl⟩ : ∃ b : F ⟶ (τ.obj E)⟦(1 : ℤ)⟧, b⟦(1 : ℤ)⟧' = v :=
        (shiftFunctor Y (1 : ℤ)).map_surjective _
      have cancel : (b ≫ e.hom⟦(1 : ℤ)⟧') ≫ e.inv⟦(1 : ℤ)⟧' = b := by
        rw [Category.assoc, ← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
      by_contra hneval
      exact none ⟨b ≫ e.hom⟦(1 : ℤ)⟧', by rw [cancel]; exact hneval⟩
    · rintro ⟨u, hu⟩ h
      rw [h, map_zero] at hu
      exact hu rfl
