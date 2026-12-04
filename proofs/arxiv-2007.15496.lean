import OMAStatements.S_arxiv_2007_15496
import Mathlib

theorem OMA.W286.sumEq {n d : ℕ} (z grid : Fin n → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d))
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (q : Equiv.Perm (Fin n)) :
    (∑ i, dist (μ + O (z i)) (O (grid (q i))) ^ 2) =
      (n * ‖μ‖ ^ 2 + 2 * inner ℝ μ (O (∑ i, z i - ∑ i, grid i))) +
        ∑ i, dist (z i) (grid (q i)) ^ 2 := by
  have h1 : ∀ i, dist (μ + O (z i)) (O (grid (q i))) ^ 2 =
      ‖μ‖ ^ 2 + 2 * inner ℝ μ (O (z i - grid (q i))) + dist (z i) (grid (q i)) ^ 2 := by
    intro i
    rw [dist_eq_norm, dist_eq_norm, add_sub_assoc, ← map_sub, norm_add_sq_real,
      LinearIsometryEquiv.norm_map]
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum, ← map_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Equiv.sum_comp q grid]

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15496.main := by
  intro n d nR z grid μ O p
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_arxiv_2007_15496.IsAssignment
    simp only [OMA.W286.sumEq z grid μ O, add_le_add_iff_left]
  · intro i
    simp [OMA.S_arxiv_2007_15496.rank]
  · intro i j
    simp only [OMA.S_arxiv_2007_15496.direction, LinearIsometryEquiv.norm_map, ← map_smul,
      LinearIsometryEquiv.inner_map_map]
