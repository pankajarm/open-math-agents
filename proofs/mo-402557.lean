import OMAStatements.S_mo_402557
import Mathlib

open CategoryTheory FirstOrder FirstOrder.Language in
theorem OMA.solution : type_of% @OMA.S_mo_402557.main := by
  intro σ τ S T C D F
  constructor
  · rintro ⟨Γ, hΓ⟩ U M hM
    rw [hΓ]
    have h1 : ∀ A, ((F.obj A).model : Type _) ⊨ Γ := by
      intro A
      have hA : F.obj A ∈ Set.range F.obj := ⟨A, rfl⟩
      rw [hΓ] at hA
      exact hA
    have h2 : (Filter.Product (U : Filter _) (fun A => ((F.obj A).model : Type _))) ⊨ Γ := by
      rw [Theory.model_iff]
      intro φ hφ
      rw [Ultraproduct.sentence_realize]
      exact Filter.Eventually.of_forall (fun A => (h1 A).realize_of_mem φ hφ)
    exact hM.theory_model_iff.1 h2
  · intro h
    refine ⟨{φ | ∀ A, ((F.obj A).model : Type _) ⊨ φ}, ?_⟩
    ext M
    constructor
    · rintro ⟨A, rfl⟩
      rw [Set.mem_ofPred_eq, Theory.model_iff]
      intro φ hφ
      exact hφ A
    · intro hM
      have hM' : (M.model : Type _) ⊨ {φ : τ.Sentence | ∀ A, ((F.obj A).model : Type _) ⊨ φ} := hM
      let X : τ.Sentence → Set _ := fun φ => {A | ((F.obj A).model : Type _) ⊨ φ}
      have hX : ∀ φ : τ.Sentence, (M.model : Type _) ⊨ φ → (X φ).Nonempty := by
        intro φ hφ
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        have hmem : φ.not ∈ {φ : τ.Sentence | ∀ A, ((F.obj A).model : Type _) ⊨ φ} := by
          intro A
          rw [Sentence.realize_not]
          intro h'
          have hA : A ∈ X φ := h'
          rw [hne] at hA
          exact hA
        exact ((Sentence.realize_not _).1 (hM'.realize_of_mem _ hmem)) hφ
      let G : Filter (OMA.S_mo_402557.Models S C) :=
        { sets := {Y | ∃ φ : τ.Sentence, (M.model : Type _) ⊨ φ ∧ X φ ⊆ Y}
          univ_sets := ⟨⊤, Sentence.realize_top _, Set.subset_univ _⟩
          sets_of_superset := by
            rintro Y Z ⟨φ, hφ, hY⟩ hYZ
            exact ⟨φ, hφ, hY.trans hYZ⟩
          inter_sets := by
            rintro Y Z ⟨φ, hφ, hY⟩ ⟨ψ, hψ, hZ⟩
            refine ⟨φ ⊓ ψ, (Sentence.realize_inf _).2 ⟨hφ, hψ⟩, ?_⟩
            intro A hA
            have hA' := (Sentence.realize_inf _).1 hA
            exact ⟨hY hA'.1, hZ hA'.2⟩ }
      have hGmem : ∀ φ : τ.Sentence, (M.model : Type _) ⊨ φ → X φ ∈ G :=
        fun φ hφ => ⟨φ, hφ, subset_rfl⟩
      have : G.NeBot := by
        rw [Filter.neBot_iff, Ne, ← Filter.empty_mem_iff_bot]
        rintro ⟨φ, hφ, hsub⟩
        obtain ⟨A, hA⟩ := hX φ hφ
        exact hsub hA
      apply h (Ultrafilter.of G) M
      rw [elementarilyEquivalent_iff]
      intro φ
      rw [Ultraproduct.sentence_realize]
      constructor
      · intro hev
        by_contra hn
        have hn' : (M.model : Type _) ⊨ φ.not := (Sentence.realize_not _).2 hn
        have h3 : X φ.not ∈ (Ultrafilter.of G : Filter _) := Ultrafilter.of_le G (hGmem _ hn')
        obtain ⟨A, h4, h5⟩ := (hev.and h3).exists
        exact ((Sentence.realize_not _).1 h5) h4
      · intro hφ
        exact Ultrafilter.of_le G (hGmem φ hφ)
