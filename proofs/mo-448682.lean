import OMAStatements.S_mo_448682
import Mathlib

theorem OMA.W3004.aux448682 :
    ∀ (k M : Type) [Field k] [CommMonoid M] (α : M →* k), OMA.S_mo_448682.IsLogPoint α →
    ∀ n : ℕ,
    (∀ lengths : OMA.S_mo_448682.NodeMonoid n →* M,
      ∃! f, OMA.S_mo_448682.Compatible α lengths f) ∧
    (∀ (lengths : OMA.S_mo_448682.NodeMonoid n →* M) (f : MvPolynomial (Fin n) k →ₐ[k] k),
      OMA.S_mo_448682.Compatible α lengths f → (f = OMA.S_mo_448682.origin k n ↔
        ∀ i : Fin n, α (lengths (OMA.S_mo_448682.nodeGenerator i)) = 0)) ∧
    (0 < n → ∃ (lengths : OMA.S_mo_448682.NodeMonoid n →* M)
      (f : MvPolynomial (Fin n) k →ₐ[k] k),
      OMA.S_mo_448682.Compatible α lengths f ∧ f ≠ OMA.S_mo_448682.origin k n) := by
  intro k M _ _ α _ n
  refine ⟨?_, ?_, ?_⟩
  · intro lengths
    refine ⟨MvPolynomial.aeval (fun i => α (lengths (OMA.S_mo_448682.nodeGenerator i))), ?_, ?_⟩
    · intro i
      simp
    · intro g hg
      apply MvPolynomial.algHom_ext
      intro i
      rw [hg i]
      simp
  · intro lengths f hf
    constructor
    · intro h i
      rw [← hf i, h]
      simp [OMA.S_mo_448682.origin]
    · intro h
      apply MvPolynomial.algHom_ext
      intro i
      rw [hf i, h i]
      simp [OMA.S_mo_448682.origin]
  · intro hn
    refine ⟨1, MvPolynomial.aeval (fun _ => (1 : k)), ?_, ?_⟩
    · intro i
      simp
    · intro h
      have h1 := congrArg (fun g : MvPolynomial (Fin n) k →ₐ[k] k => g (MvPolynomial.X ⟨0, hn⟩)) h
      simp [OMA.S_mo_448682.origin] at h1

theorem OMA.solution : type_of% @OMA.S_mo_448682.main := OMA.W3004.aux448682
