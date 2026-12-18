import OMAStatements.S_mo_285768

open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_285768.main := by
  intro X Y S f g _ _ _ _
  refine ⟨?_, fun _ => f.surjective.connectedSpace f.continuous⟩
  have hqc : QuasiCompact g := by
    refine ⟨fun U hU hUc => ?_⟩
    have hcomp : IsCompact ((f ≫ g).base ⁻¹' U) :=
      QuasiCompact.isCompact_preimage (f := f ≫ g) U hU hUc
    have himg : f.base '' ((f ≫ g).base ⁻¹' U) = g.base ⁻¹' U := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage, Scheme.Hom.comp_base, TopCat.hom_comp,
        ContinuousMap.comp_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        obtain ⟨x, rfl⟩ := f.surjective y
        exact ⟨x, hy, rfl⟩
    rw [← himg]
    exact hcomp.image f.continuous
  have huc : UniversallyClosed g := by
    refine ⟨fun {X' Y'} i₁ i₂ f' hpb => ?_⟩
    let p : Limits.pullback f i₁ ⟶ X' := Limits.pullback.snd f i₁
    have hpb_f : IsPullback (Limits.pullback.fst f i₁) p f i₁ :=
      IsPullback.of_hasPullback f i₁
    have hp_surj : Surjective p :=
      MorphismProperty.of_isPullback hpb_f inferInstance
    have hpb_comp : IsPullback (p ≫ f') (Limits.pullback.fst f i₁) i₂ (f ≫ g) :=
      hpb_f.flip.paste_horiz hpb
    have hclosed_comp : IsClosedMap (p ≫ f').base :=
      UniversallyClosed.universally_isClosedMap (f := f ≫ g) _ _ _ hpb_comp
    intro Z hZ
    have himg : f'.base '' Z = (p ≫ f').base '' (p.base ⁻¹' Z) := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage, Scheme.Hom.comp_base, TopCat.hom_comp,
        ContinuousMap.comp_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨x, rfl⟩ := hp_surj.surj y
        exact ⟨x, hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨p.base x, hx, rfl⟩
    rw [himg]
    exact hclosed_comp _ (hZ.preimage p.continuous)
  exact ⟨⟩
