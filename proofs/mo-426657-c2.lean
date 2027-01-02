import OMAStatements.S_mo_426657_c2

open CategoryTheory CategoryTheory.Limits CategoryTheory.Presheaf Opposite

theorem OMA.solution : type_of% @OMA.S_mo_426657_c2.main := by
  intro C instC D instD colD κ reg
  refine ⟨?_, ?_, ?_⟩
  · intro A
    let L := uliftYoneda.{0}.leftKanExtension A
    have h := uliftYonedaAdjunction.{0} L (uliftYoneda.{0}.leftKanExtensionUnit A)
    exact ⟨L, h.isLeftAdjoint, ⟨isExtensionAlongULiftYoneda.{0} A⟩⟩
  · intro L M hL
    let e := L.homEquivOfIsLeftKanExtension (𝟙 (uliftYoneda.{0} ⋙ L)) M
    have h : (fun η : L ⟶ M => Functor.whiskerLeft uliftYoneda.{0} η) = e := by
      funext η
      change Functor.whiskerLeft _ η = 𝟙 _ ≫ Functor.whiskerLeft _ η
      rw [Category.id_comp]
    rw [h]
    exact e.bijective
  · intro L hL
    constructor
    · intro h c
      exact h _ (by infer_instance)
    intro h P hP
    let A := uliftYoneda.{0} ⋙ L
    let G := restrictedULiftYoneda.{0} A
    have adj : L ⊣ G := uliftYonedaAdjunction.{0} L (𝟙 A)
    have accessible : G.IsCardinalAccessible κ := by
      constructor
      intro J instJ filtered
      apply preservesColimitsOfShape_of_evaluation
      intro c
      have hc : IsCardinalPresentable (A.obj c.unop) κ := h c.unop
      have au := (isCardinalPresentable_iff_isCardinalAccessible_uliftCoyoneda_obj.{0}
        (A.obj c.unop) κ).mp hc
      exact Functor.preservesColimitsOfShape_of_isCardinalAccessible
        (uliftCoyoneda.{0}.obj (op (A.obj c.unop))) κ J
    exact adj.isCardinalPresentable_leftAdjoint_obj κ P
