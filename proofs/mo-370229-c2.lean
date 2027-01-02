import OMAStatements.S_mo_370229_c2
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Proper

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_370229_c2.main := by
  intro X Y S _ π ρ _ _ 𝒰 F hs
  constructor
  · intro h
    choose c hc he using h
    have compat (i) {W : Scheme.{0}} (u : W ⟶ 𝒰.X i) (s : S)
        (v : W ⟶ π.fiber s) (hv : v ≫ π.fiberι s = u ≫ 𝒰.f i) :
        v ≫ F s ≫ ρ.fiberι s = u ≫ c i := by
      have H := congrArg (fun k => pullback.lift v u hv ≫ k) (he i s)
      simpa only [pullback.lift_fst_assoc,pullback.lift_snd_assoc] using H
    have overlap (i j) :
        pullback.fst (𝒰.f i) (𝒰.f j) ≫ c i = pullback.snd _ _ ≫ c j := by
      let W := pullback (𝒰.f i) (𝒰.f j)
      let a : W ⟶ 𝒰.X i := pullback.fst _ _
      let b : W ⟶ 𝒰.X j := pullback.snd _ _
      have : IsReduced W := isReduced_of_isOpenImmersion a
      have hab : a ≫ 𝒰.f i = b ≫ 𝒰.f j := pullback.condition
      change a ≫ c i = b ≫ c j
      apply ext_of_fromSpecResidueField_eq _ _ ρ Set.univ dense_univ
      · intro t _
        let k := a ≫ 𝒰.f i
        let v := Spec.map (k.residueFieldMap t) ≫ π.asFiberHom (k t)
        have hv : v ≫ π.fiberι _ = W.fromSpecResidueField t ≫ k := by
          dsimp only [v]
          rw [Category.assoc, π.asFiberHom_fiberι,
            k.SpecMap_residueFieldMap_fromSpecResidueField]
        rw [← Category.assoc, ← Category.assoc]
        exact (compat i (W.fromSpecResidueField t ≫ a) _ v
          (by rw [Category.assoc]; exact hv)).symm.trans
          (compat j (W.fromSpecResidueField t ≫ b) _ v
            (by rw [Category.assoc (W.fromSpecResidueField t),← hab]; exact hv))
      · rw [Category.assoc,Category.assoc,hc,hc,← Category.assoc,hab,Category.assoc]
    let q := 𝒰.glueMorphisms c overlap
    have hq (i) : 𝒰.f i ≫ q = c i := 𝒰.ι_glueMorphisms c overlap i
    have base : q ≫ ρ = π := by
      apply 𝒰.hom_ext
      intro i
      rw [← Category.assoc,hq,hc]
    have fibre (s) : π.fiberι s ≫ q = F s ≫ ρ.fiberι s := by
      apply Scheme.Cover.hom_ext (𝒰.pullback₁ (π.fiberι s))
      change ∀ i : 𝒰.I₀, pullback.fst (π.fiberι s) (𝒰.f i) ≫ π.fiberι s ≫ q =
        pullback.fst (π.fiberι s) (𝒰.f i) ≫ F s ≫ ρ.fiberι s
      intro i
      rw [← Category.assoc,pullback.condition,Category.assoc,hq]
      exact (he i s).symm
    have : IsProper (q ≫ ρ) := base.symm ▸ inferInstanceAs (IsProper π)
    refine ⟨q,⟨base,IsProper.of_comp _ ρ,?_,fibre⟩,?_⟩
    · intro y
      obtain ⟨x,hx⟩ := hs _ (ρ.asFiber y)
      refine ⟨π.fiberι _ x,?_⟩
      rw [← Scheme.Hom.comp_apply,fibre,Scheme.Hom.comp_apply,hx,ρ.fiberι_asFiber]
    · rintro g ⟨hg,_,_,hgf⟩
      apply ext_of_fromSpecResidueField_eq _ _ ρ Set.univ dense_univ _ (hg.trans base.symm)
      intro x _
      rw [← π.asFiberHom_fiberι x,Category.assoc,Category.assoc,hgf,fibre]
  · rintro ⟨q,⟨hq,_,_,hf⟩,_⟩ i
    refine ⟨𝒰.f i ≫ q,by rw [Category.assoc,hq],?_⟩
    intro s
    rw [← hf,← Category.assoc,pullback.condition,Category.assoc]
