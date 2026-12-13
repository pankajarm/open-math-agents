import OMAStatements.S_mo_495896
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_495896.main := by
  intro A B A' B' _ _ _ _ f g α β hsq
  have hmem : ∀ x : f.ker, α x.1 ∈ g.ker := by
    intro x
    rw [MonoidHom.mem_ker]
    have h1 := congrArg (fun h : A →* B' => h x.1) hsq
    simp only [MonoidHom.comp_apply] at h1
    rw [← h1, (MonoidHom.mem_ker).1 x.2, map_one]
  let γ : f.ker →* g.ker := (α.comp f.ker.subtype).codRestrict g.ker (fun x => hmem x)
  have hγ : ∀ x : f.ker, (γ x : A') = α x.1 := fun x => rfl
  have hinj : Function.Injective α → Function.Injective γ := by
    intro hα x y hxy
    apply Subtype.ext
    apply hα
    rw [← hγ, ← hγ, hxy]
  have hsurj : Function.Surjective α → Function.Injective β → Function.Surjective γ := by
    intro hα hβ y
    obtain ⟨x, hx⟩ := hα y.1
    have hfx : f x = 1 := by
      apply hβ
      have h1 := congrArg (fun h : A →* B' => h x) hsq
      simp only [MonoidHom.comp_apply] at h1
      rw [h1, hx, (MonoidHom.mem_ker).1 y.2, map_one]
    refine ⟨⟨x, (MonoidHom.mem_ker).2 hfx⟩, ?_⟩
    apply Subtype.ext
    rw [hγ]
    exact hx
  refine ⟨γ, ⟨hγ, hinj, hsurj, fun h1 h2 => ⟨hinj h1.1, hsurj h1.2 h2.1⟩⟩, ?_⟩
  rintro γ' ⟨hγ', -⟩
  ext x
  rw [hγ', hγ]
