import OMAStatements.S_mo_389789

open CategoryTheory CategoryTheory.PreGaloisCategory

theorem OMA.solution : type_of% @OMA.S_mo_389789.main := by
  intro C _ _ F _
  refine ⟨fun {A B} f => autMapHom f.val, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro A B f σ
    exact comp_autMap f.val σ
  · intro A
    refine MonoidHom.ext fun σ => ?_
    show autMap (𝟙 A.obj) σ = σ
    exact autMap_unique _ σ σ (by simp)
  · intro A B D f g
    refine MonoidHom.ext fun σ => ?_
    show autMap (f.val ≫ g.val) σ = autMap g.val (autMap f.val σ)
    rw [autMap_comp]
    rfl
  · intro t ht
    funext A B f
    refine MonoidHom.ext fun σ => ?_
    exact (autMap_unique f.val σ (t f σ) (ht.1 f σ)).symm
