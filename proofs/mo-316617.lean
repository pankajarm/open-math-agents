import OMAStatements.S_mo_316617

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_316617.main := by
  intro C _ _ D _ _ L _ R hE
  obtain ⟨Z, ⟨e0⟩⟩ := hE.mem_essImage (𝟙_ D)
  let e : L.obj R ⊗ Z ≅ 𝟙_ D := e0
  have key : ∀ (Y : D) (f : Y ⟶ L.obj R),
      f = toUnit Y ≫ e.inv ≫ fst (L.obj R) Z := by
    intro Y f
    have h1 : lift f (toUnit Y ≫ e.inv ≫ snd (L.obj R) Z) = toUnit Y ≫ e.inv := by
      calc lift f (toUnit Y ≫ e.inv ≫ snd (L.obj R) Z)
          = (lift f (toUnit Y ≫ e.inv ≫ snd (L.obj R) Z) ≫ e.hom) ≫ e.inv := by simp
        _ = toUnit Y ≫ e.inv := by rw [toUnit_unique (_ ≫ e.hom) (toUnit Y)]
    have h2 := congrArg (· ≫ fst (L.obj R) Z) h1
    simpa using h2
  have hT : IsTerminal (L.obj R) :=
    IsTerminal.ofUniqueHom (fun Y => toUnit Y ≫ e.inv ≫ fst (L.obj R) Z)
      (fun Y f => key Y f)
  refine ⟨⟨hT⟩, fun X => ?_⟩
  rw [← CartesianMonoidalCategory.prodComparison_snd]
  have : IsIso (snd (L.obj R) (L.obj X)) :=
    ⟨⟨lift (hT.from _) (𝟙 _), by
      constructor
      · apply hom_ext
        · simp only [Category.assoc, lift_fst, Category.id_comp]
          exact hT.hom_ext _ _
        · simp
      · simp⟩⟩
  infer_instance
