import OMAStatements.S_mo_76583_c2

open CategoryTheory CategoryTheory.Category

namespace BigPull76583

private theorem lift {B Q D : Type} [Category B] [Category Q] [Category D]
    (q : B ⥤ Q) (L : Q ⥤ B) (a : L ⊣ q) (G : B ⥤ D) (H : Q ⥤ D)
    (τ : q ⋙ H ⟶ G) :
    ∃! σ : H ⟶ L ⋙ G, ∀ A : B,
      σ.app (q.obj A) ≫ G.map (a.counit.app A) = τ.app A := by
  let σ : H ⟶ L ⋙ G :=
    { app := fun M => H.map (a.unit.app M) ≫ τ.app (L.obj M)
      naturality := by
        intro M N f
        have u := a.unit.naturality f
        have v := τ.naturality (L.map f)
        dsimp at u v ⊢
        rw [← assoc, ← H.map_comp, u, H.map_comp, assoc, v, assoc] }
  refine ⟨σ, ?_, ?_⟩
  · intro A
    have v := τ.naturality (a.counit.app A)
    dsimp at v
    change (H.map _ ≫ τ.app _) ≫ _ = _
    rw [assoc, ← v, ← assoc, ← H.map_comp, a.right_triangle_components, H.map_id, id_comp]
  · intro ρ hρ
    apply NatTrans.ext
    funext M
    have v := ρ.naturality (a.unit.app M)
    dsimp at v
    change ρ.app M = H.map _ ≫ τ.app _
    rw [← hρ (L.obj M), ← assoc, v, assoc, ← G.map_comp,
      a.left_triangle_components, G.map_id, comp_id]

end BigPull76583

theorem OMA.solution : type_of% @OMA.S_mo_76583_c2.main := by
  intro BigY BigX DY DX _ _ _ _ qY qX pull L a F derived
  refine ⟨?_, ?_, ?_⟩
  · intro D _ K H τ
    exact BigPull76583.lift qY L a (F ⋙ K) H τ
  · intro M h
    have he : a.counit.app (L.obj M) = inv (L.map (a.unit.app M)) := by
      apply (cancel_epi (L.map (a.unit.app M))).mp
      exact (a.left_triangle_components M).trans (IsIso.hom_inv_id (L.map (a.unit.app M))).symm
    rw [he]
    infer_instance
  · intro push R adj adj'
    exact ⟨a.comp (adj.comp adj')⟩
