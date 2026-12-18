import OMAStatements.S_mo_511854

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_511854

open OMA.S_mo_511854

private lemma isPullback_zeroInclusion {X E : Scheme} (π : E ⟶ X) (s z : X ⟶ E)
    (hs : s ≫ π = 𝟙 X) (hz : z ≫ π = 𝟙 X) :
    IsPullback (zeroInclusion s z) (zeroInclusion s z) z s := by
  refine IsPullback.of_isLimit (c := PullbackCone.mk (zeroInclusion s z) (zeroInclusion s z)
    (equalizer.condition s z).symm) ?_
  refine PullbackCone.isLimitAux' _ fun t => ?_
  have hfg : t.fst = t.snd := by
    calc t.fst = t.fst ≫ 𝟙 X := (Category.comp_id _).symm
      _ = t.fst ≫ (z ≫ π) := by rw [hz]
      _ = (t.fst ≫ z) ≫ π := (Category.assoc _ _ _).symm
      _ = (t.snd ≫ s) ≫ π := by rw [t.condition]
      _ = t.snd ≫ (s ≫ π) := Category.assoc _ _ _
      _ = t.snd ≫ 𝟙 X := by rw [hs]
      _ = t.snd := Category.comp_id _
  have hcond : t.fst ≫ s = t.fst ≫ z := by
    rw [hfg, ← t.condition, hfg]
  refine ⟨equalizer.lift t.fst hcond, ?_, ?_, ?_⟩
  · exact equalizer.lift_ι t.fst hcond
  · rw [← hfg]; exact equalizer.lift_ι t.fst hcond
  · intro m hm _
    dsimp [zeroInclusion] at hm
    exact equalizer.hom_ext (hm.trans (equalizer.lift_ι t.fst hcond).symm)

private lemma isProper_zeroInclusion {X E : Scheme} (π : E ⟶ X) (s z : X ⟶ E)
    (hs : s ≫ π = 𝟙 X) (hz : z ≫ π = 𝟙 X) (hclosed : IsClosedImmersion z) :
    IsProper (zeroInclusion s z) := by
  have hpb := isPullback_zeroInclusion π s z hs hz
  have : IsClosedImmersion (zeroInclusion s z) :=
    MorphismProperty.of_isPullback hpb hclosed
  infer_instance

private lemma constantSection_comp_lineProjection (a : ℚ) :
    constantSection a ≫ lineProjection = 𝟙 point := by
  change Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)) ≫
      Spec.map (CommRingCat.ofHom Polynomial.C) = 𝟙 (Spec (CommRingCat.of ℚ))
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom Polynomial.C ≫ CommRingCat.ofHom (Polynomial.evalRingHom a) =
      𝟙 (CommRingCat.of ℚ) := by
    ext x
    simp
  rw [h, Spec.map_id]

private lemma isEmpty_zeroScheme_one_zero :
    IsEmpty (zeroScheme (constantSection 1) (constantSection 0)) := by
  refine ⟨fun x => ?_⟩
  let Z := zeroScheme (constantSection 1) (constantSection 0)
  let i : Z ⟶ point := zeroInclusion (constantSection 1) (constantSection 0)
  have hcond : i ≫ constantSection 1 = i ≫ constantSection 0 := equalizer.condition _ _
  -- Apply the stalk map at `x` to `Polynomial.X` via `Spec.map`!
  -- Even simpler: apply `Scheme.Hom.appTop` to `hcond`!
  have happ := congrArg (fun f : Z ⟶ line => f.appTop) hcond
  have h1 : (i ≫ constantSection 1).appTop ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv Polynomial.X) = 1 := by
    rw [Scheme.Hom.comp_appTop]
    have hspec : (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : ℚ)))).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv Polynomial.X) =
        (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv (1 : ℚ) := by
      have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.evalRingHom (1 : ℚ)))
      have h2 := ConcreteCategory.congr_hom hnat Polynomial.X
      change (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv (Polynomial.eval (1 : ℚ) Polynomial.X) =
        (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : ℚ)))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv Polynomial.X) at h2
      rw [Polynomial.eval_X] at h2
      exact h2.symm
    change i.appTop ((Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : ℚ)))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv Polynomial.X)) = 1
    rw [hspec, map_one]
    exact map_one i.appTop.hom
  have h0 : (i ≫ constantSection 0).appTop ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv Polynomial.X) = 0 := by
    rw [Scheme.Hom.comp_appTop]
    have hspec : (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ)))).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv Polynomial.X) =
        (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv (0 : ℚ) := by
      have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ)))
      have h2 := ConcreteCategory.congr_hom hnat Polynomial.X
      change (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv (Polynomial.eval (0 : ℚ) Polynomial.X) =
        (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ)))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv Polynomial.X) at h2
      rw [Polynomial.eval_X] at h2
      exact h2.symm
    change i.appTop ((Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ)))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv Polynomial.X)) = 0
    rw [hspec, map_zero]
    exact map_zero i.appTop.hom
  have h10 : (1 : Γ(Z, ⊤)) = 0 := by
    rw [← h1, ← h0, happ]
  have hstalk : (1 : Z.presheaf.stalk x) = 0 := by
    have := congrArg (Z.presheaf.germ ⊤ x trivial) h10
    simpa using this
  exact zero_ne_one hstalk.symm

private lemma main_proof : type_of% @OMA.S_mo_511854.main := by
  refine ⟨fun X E π s z hs hz => ⟨isPullback_zeroInclusion π s z hs hz,
    isProper_zeroInclusion π s z hs hz⟩,
    constantSection_comp_lineProjection, isEmpty_zeroScheme_one_zero, ?_⟩
  intro A _ flatPull push ⟨β, hβ⟩
  haveI : IsEmpty (zeroScheme (constantSection 1) (constantSection 0)) := isEmpty_zeroScheme_one_zero
  have hβ0 : β = 0 := Subsingleton.elim β 0
  rw [hβ0, map_zero, AddEquiv.symm_apply_apply] at hβ
  exact zero_ne_one hβ

end OMA.P_mo_511854

theorem OMA.solution : type_of% @OMA.S_mo_511854.main :=
  OMA.P_mo_511854.main_proof
