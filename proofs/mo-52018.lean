import OMAStatements.S_mo_52018

namespace OMA.S_mo_52018.Sol6

theorem L (X Y T : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (A : X → Set (T → T → ℂ)) (B : Y → Set (T → T → ℂ)) (e : X ≃ Y)
    (h : ∀ x f, f ∈ A x ↔ Function.swap f ∈ B (e x))
    (hA : ∀ U : Set X, IsOpen U ↔ ∀ z ∈ U, ∃ f ∈ A z, ∃ S : Finset (T × T), ∃ r : ℝ, 0 < r ∧
        ∀ w, (∃ g ∈ A w, ∀ t ∈ S, dist (f t.1 t.2) (g t.1 t.2) < r) → w ∈ U)
    (hB : ∀ U : Set Y, IsOpen U ↔ ∀ z ∈ U, ∃ f ∈ B z, ∃ S : Finset (T × T), ∃ r : ℝ, 0 < r ∧
        ∀ w, (∃ g ∈ B w, ∀ t ∈ S, dist (f t.1 t.2) (g t.1 t.2) < r) → w ∈ U)
    (U : Set Y) (hU : IsOpen U) : IsOpen (e ⁻¹' U) := by
  rw [hB] at hU
  rw [hA]
  intro x hx
  obtain ⟨f, hf, S, r, hr, H⟩ := hU (e x) hx
  refine ⟨Function.swap f, ?_, S.map (Equiv.prodComm T T).toEmbedding, r, hr, ?_⟩
  · rw [h]; exact hf
  · rintro w ⟨g, hg, hS⟩
    show e w ∈ U
    apply H
    refine ⟨Function.swap g, (h w g).1 hg, ?_⟩
    intro t ht
    have := hS (Prod.swap t) (Finset.mem_map_of_mem _ ht)
    simpa [Function.swap] using this

end OMA.S_mo_52018.Sol6

open OMA.S_mo_52018.Sol6 in
theorem OMA.solution : type_of% @OMA.S_mo_52018.main := by
  intro X Y T _ _ A B e h basis hA hB U
  constructor
  · intro hU
    have h' : ∀ y f, f ∈ B y ↔ Function.swap f ∈ A (e.symm y) := by
      intro y f
      rw [h]
      simp
    have := L Y X T B A e.symm h' hB hA _ hU
    simpa using this
  · exact L X Y T A B e h hA hB U
