import OMAStatements.S_mo_345725
import Mathlib
-- Credit: @pankajarm

theorem OMA.helper_345725_countable (n : ℕ) : Countable (MvPolynomial (Fin n) ℚ) := by
  exact (AddMonoidAlgebra.coeff_injective (R := ℚ) (M := Fin n →₀ ℕ)).countable

theorem OMA.helper_345725_no_hom (B : Type) [CommRing B] [Nontrivial B] [Algebra ℚ B]
    [Algebra.FiniteType ℚ B] : ¬ Nonempty (ℝ →ₐ[ℚ] B) := by
  rintro ⟨φ⟩
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType ℚ B)
  have := OMA.helper_345725_countable n
  have : Countable B := hf.countable
  have hinj : Function.Injective φ := φ.toRingHom.injective
  have : Countable ℝ := hinj.countable
  exact Cardinal.not_countable_real (Set.countable_univ)

theorem OMA.solution : type_of% @OMA.S_mo_345725.main := by
  refine ⟨inferInstance, ⟨AlgHom.id ℚ ℝ⟩, ?_⟩
  intro B _ _ _ _
  exact OMA.helper_345725_no_hom B
