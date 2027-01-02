import OMAStatements.S_arxiv_2210_13675_c2
open OMA.S_arxiv_2210_13675_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_13675_c2.main := by
  intro G H _ _ _ _ π hπ n ρ hρ L _ _ τ compat triv
  have ker (g : G) (hg : π g = 1) : ρ g = 1 := by
    apply LinearEquiv.ext
    intro v
    have hv := compat g v
    rw [triv g hg] at hv
    funext i
    apply Rat.cast_injective (α := L)
    exact congrFun hv i
  have fiber (a b : G) (he : π a = π b) : ρ a = ρ b := by
    have h : π (a⁻¹ * b) = 1 := by rw [map_mul, map_inv, he, inv_mul_cancel]
    have h' := ker _ h
    rw [map_mul, map_inv] at h'
    exact (inv_mul_eq_one.mp h')
  let s (h : H) := Classical.choose (hπ.surjective h)
  have hs (h : H) : π (s h) = h := Classical.choose_spec (hπ.surjective h)
  let σ : H →* Aut ℚ n :=
    { toFun := fun h => ρ (s h)
      map_one' := ker _ (hs 1)
      map_mul' := fun a b => by
        rw [← map_mul]
        exact fiber _ _ (by rw [hs, map_mul, hs, hs]) }
  have lift (g : G) : σ (π g) = ρ g := fiber _ _ (hs _)
  refine ⟨σ, ⟨⟨?_,?_⟩,lift,?_⟩,?_⟩
  · apply hρ.1.subset
    rintro _ ⟨h,rfl⟩
    exact ⟨s h,rfl⟩
  · intro A
    apply hπ.isCoinducing.isOpen_preimage.mp
    have he : π ⁻¹' {h | σ h = A} = {g | ρ g = A} := by
      ext g
      exact (congrArg (· = A) (lift g)).to_iff
    rw [he]
    exact hρ.2 A
  · intro m η f
    constructor
    · intro hf g v
      rw [← lift]
      exact hf _ _
    · intro hf h v
      obtain ⟨g,rfl⟩ := hπ.surjective h
      rw [lift]
      exact hf _ _
  · intro σ' h'
    apply MonoidHom.ext
    intro h
    obtain ⟨g,rfl⟩ := hπ.surjective h
    exact (h'.2.1 g).trans (lift g).symm
