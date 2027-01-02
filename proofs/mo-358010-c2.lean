import OMAStatements.S_mo_358010_c2
open OMA.S_mo_358010_c2 CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_358010_c2.main := by
  intro C _ _ _ T Z t z B _ i j dis
  constructor
  · intro h X Y f
    obtain ⟨Q, q, sq⟩ := h B
    have eq : i = j := sq.hom_ext (t.hom_ext _ _) (t.hom_ext _ _)
    let a : T ⟶ Z := dis.lift (𝟙 T) (𝟙 T) (by rw [eq])
    let b := t.from Y ≫ a
    haveI := z.isIso_to b
    haveI := z.isIso_to (f ≫ b)
    have e : f = (f ≫ b) ≫ inv b := by simp
    rw [e]
    infer_instance
  · intro h G _
    haveI := h G T (t.from G)
    exact ⟨T, 𝟙 T, IsPullback.of_horiz_isIso ⟨rfl⟩⟩
