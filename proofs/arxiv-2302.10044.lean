import OMAStatements.S_arxiv_2302_10044
import Mathlib
-- Credit: @pankajarm

open scoped BigOperators MonoidAlgebra

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10044.main := by
  intro G _ _ x
  simp only [OMA.S_arxiv_2302_10044.characterIdempotent, Finset.smul_sum, MonoidAlgebra.smul_single]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hs : ∀ (r : MulChar G ℂ → ℂ), ∑ χ, MonoidAlgebra.single g⁻¹ (r χ) =
      MonoidAlgebra.single g⁻¹ (∑ χ, r χ) := fun r =>
    (map_sum (MonoidAlgebra.singleAddHom (R := ℂ) g⁻¹) r Finset.univ).symm
  rw [hs, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun χ _ => ?_
  simp only [smul_eq_mul]
  ring
