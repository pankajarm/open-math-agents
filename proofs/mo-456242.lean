import OMAStatements.S_mo_456242

theorem OMA.solution : type_of% @OMA.S_mo_456242.main := by
  intro R U V _ _ _ _ _ K L h1 h2
  choose g hg hu using h1
  have hspec : ∀ u v, (u, v) ∈ L ↔ g u = v := by
    intro u v
    constructor
    · intro h; exact (hu u v h).symm
    · rintro rfl; exact hg u
  let f : U →ₗ[R] V :=
    { toFun := g
      map_add' := fun x y => by
        rw [← hspec]
        have := L.add_mem (hg x) (hg y)
        simpa using this
      map_smul' := fun r x => by
        rw [← hspec]
        have := L.smul_mem r (hg x)
        simpa using this }
  refine ⟨f, ⟨fun u => h2 u _ (hg u), hspec⟩, ?_⟩
  rintro f' ⟨-, hf'⟩
  ext u
  exact ((hspec u (f' u)).mp ((hf' u (f' u)).mpr rfl)).symm
