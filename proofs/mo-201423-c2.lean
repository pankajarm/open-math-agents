import OMAStatements.S_mo_201423_c2
open AlgebraicGeometry CategoryTheory Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_201423_c2.main := by
  intro S G g U P π f h
  have hf (i : U.I₀) : IsOpenImmersion.presheaf (f i) := by
    have hc : IsOpenImmersion.presheaf (yoneda.map (U.f i)) :=
      MorphismProperty.relative_map (P := @IsOpenImmersion) (by infer_instance)
    exact (MorphismProperty.relative_isStableUnderBaseChange
      (F := yoneda) (@IsOpenImmersion)).of_isPullback (h i) hc
  have hs : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc f) := by
    constructor
    intro T x
    let s : yoneda.obj T ⟶ P.1 := yonedaEquiv.symm x
    let p : T ⟶ S := yonedaEquiv (s ≫ π)
    have ep : yoneda.map p = s ≫ π := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_yoneda_map]
    refine Scheme.zariskiTopology.superset_covering ?_
      (Scheme.zariskiTopology.pullback_stable p U.mem_grothendieckTopology)
    rintro V γ ⟨W,a,_,⟨i⟩,fac⟩
    have eq : yoneda.map a ≫ yoneda.map (U.f i) = (yoneda.map γ ≫ s) ≫ π := by
      rw [← Functor.map_comp, fac, Functor.map_comp, ep, Category.assoc]
    let m := (h i).lift (yoneda.map a) (yoneda.map γ ≫ s) eq
    have hm : m ≫ f i = yoneda.map γ ≫ s := (h i).lift_snd _ _ _
    let t := m ≫ Sigma.ι (fun j => yoneda.obj (pullback g (U.f j))) i
    refine ⟨yonedaEquiv t, ?_⟩
    change (Sigma.desc f).app (op V) (yonedaEquiv t) = P.1.map γ.op x
    rw [← yonedaEquiv_comp]
    dsimp only [t]
    rw [Category.assoc, Sigma.ι_desc, hm, ← yonedaEquiv_naturality]
    exact congrArg (P.1.map γ.op) (yonedaEquiv.apply_symm_apply x)
  exact Scheme.LocalRepresentability.isRepresentable hf
