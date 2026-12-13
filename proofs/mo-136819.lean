import OMAStatements.S_mo_136819
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_136819 in
theorem OMA.x217w3_all136819 :
    (∀ N : ℕ,
      (boundaryComplex N).card = 2 ^ N - 1 ∧
      (∀ σ ∈ boundaryComplex N, ∀ τ ⊆ σ, τ ∈ boundaryComplex N)) ∧
    (∀ (N : ℕ) (K : Finset (Finset (Fin N))),
      Finset.univ ∉ K →
      K ⊆ boundaryComplex N ∧ geoReal K ⊆ simplexBoundary N) ∧
    (∀ (N : ℕ) (K : Finset (Finset (Fin N))),
      K.image (fun σ => σ.image Fin.castSucc) ⊆ boundaryComplex (N + 1)) := by
  refine ⟨fun N => ⟨?_, ?_⟩, fun N K hK => ⟨?_, ?_⟩, fun N K => ?_⟩
  · unfold boundaryComplex
    rw [Finset.card_erase_of_mem (Finset.mem_powerset_self _), Finset.card_powerset,
      Finset.card_univ, Fintype.card_fin]
  · intro σ hσ τ hτ
    unfold boundaryComplex at *
    rw [Finset.mem_erase] at *
    refine ⟨fun h => hσ.1 ?_, Finset.mem_powerset.2 (Finset.subset_univ _)⟩
    rw [h] at hτ
    exact Finset.univ_subset_iff.1 hτ
  · intro σ hσ
    unfold boundaryComplex
    rw [Finset.mem_erase]
    exact ⟨fun h => hK (h ▸ hσ), Finset.mem_powerset.2 (Finset.subset_univ _)⟩
  · rintro x ⟨h0, h1, σ, hσ, hx⟩
    refine ⟨h0, h1, ?_⟩
    have hne : σ ≠ Finset.univ := fun h => hK (h ▸ hσ)
    obtain ⟨i, hi⟩ : ∃ i, i ∉ σ := by
      by_contra hcon
      push Not at hcon
      exact hne (Finset.eq_univ_iff_forall.2 hcon)
    refine ⟨i, ?_⟩
    by_contra h
    exact hi (hx i h)
  · intro τ hτ
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hτ
    unfold boundaryComplex
    rw [Finset.mem_erase]
    refine ⟨fun h => ?_, Finset.mem_powerset.2 (Finset.subset_univ _)⟩
    have hl : Fin.last N ∈ σ.image Fin.castSucc := by rw [h]; exact Finset.mem_univ _
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hl
    exact (Fin.castSucc_lt_last j).ne hj

theorem OMA.solution : type_of% @OMA.S_mo_136819.main := OMA.x217w3_all136819
