import OMAStatements.S_mo_418360

open OMA.S_mo_418360

namespace OMA.P_mo_418360

theorem proof : type_of% @OMA.S_mo_418360.main := by
  intro n R x D B₂ B₄ hB₂ hB₄ q
  have hB₂_sq : ∀ i : Fin n, 9 * (B₂ * B₂) i i = ∑ j : Fin n, jacobi R x i j * jacobi R x j i := by
    intro i
    simp only [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have h1 := hB₂ i j
    have h2 := hB₂ j i
    calc 9 * (B₂ i j * B₂ j i) = (3 * B₂ i j) * (3 * B₂ j i) := by ring
      _ = (-jacobi R x i j) * (-jacobi R x j i) := by rw [h1, h2]
      _ = jacobi R x i j * jacobi R x j i := by ring
  have htr : 90 * B₄.trace = -(9 * D.trace + 2 * sharp R R x) := by
    simp only [Matrix.trace, Matrix.diag, sharp, Finset.mul_sum]
    have h1 : ∀ i : Fin n, 90 * B₄ i i = -(9 * D i i + 2 * ∑ j : Fin n, jacobi R x i j * jacobi R x j i) := by
      intro i
      have h4 := hB₄ i i
      have h2 := hB₂_sq i
      linarith
    simp_rw [h1, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  constructor
  · intro h
    linarith
  · intro h
    linarith

end OMA.P_mo_418360

theorem OMA.solution : type_of% @OMA.S_mo_418360.main :=
  OMA.P_mo_418360.proof
