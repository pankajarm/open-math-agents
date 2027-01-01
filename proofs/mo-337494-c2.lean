import OMAStatements.S_mo_337494_c2
open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_337494_c2.main := by
  intro S T j A B _ _ _ _ a b i p split
  obtain ⟨u,hu⟩ := (b A inferInstance).2 i
  obtain ⟨v,hv⟩ := (a B inferInstance).2 p
  change (Over.pullback j).map u = i at hu
  change (Over.pullback j).map v = p at hv
  have uv : u ≫ v = 𝟙 A := by
    apply (a A inferInstance).1
    change (Over.pullback j).map (u ≫ v) = (Over.pullback j).map (𝟙 A)
    rw [Functor.map_comp, hu, hv, split, CategoryTheory.Functor.map_id]
  have sep : IsSeparated (v.left ≫ A.hom) := by rw [Over.w]; infer_instance
  have sv : IsSeparated v.left := IsSeparated.of_comp v.left A.hom
  have pair : IsClosedImmersion (u.left ≫ v.left) := by
    rw [← Over.comp_left, uv, Over.id_left]
    infer_instance
  have closed : IsClosedImmersion u.left := IsClosedImmersion.of_comp u.left v.left
  refine ⟨⟨u,v,hu,hv,uv,closed⟩, ?_, ?_⟩
  · rw [← Over.w u]
    infer_instance
  · refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ x => ?_⟩
    let F := Over.pullback x
    have split' : F.map u ≫ F.map v = 𝟙 _ := by
      rw [← Functor.map_comp, uv, CategoryTheory.Functor.map_id]
    have hf : (F.map u).left ≫ (F.map v).left = 𝟙 _ := by
      rw [← Over.comp_left, split', Over.id_left]
    have conn : ConnectedSpace (F.obj B).left :=
      GeometricallyConnected.geometrically_connectedSpace x _ _ (.of_hasPullback B.hom x)
    have sur : Function.Surjective (F.map v).left := by
      intro z
      refine ⟨(F.map u).left z, ?_⟩
      rw [← Scheme.Hom.comp_apply, hf]
      rfl
    exact sur.connectedSpace (F.map v).left.continuous
