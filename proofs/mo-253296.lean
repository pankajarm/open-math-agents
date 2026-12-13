import OMAStatements.S_mo_253296
import Mathlib
-- Credit: @pankajarm

theorem x216w7_ite_iff {R : Type} [CommRing R] [Nontrivial R] (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then (1:R) else 0) = if q then 1 else 0) ↔ (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem OMA.solution : type_of% @OMA.S_mo_253296.main := by
  intro V R _ _ _ _ G _ σ P
  have hP : P = σ.toPEquiv.toMatrix := rfl
  have h1 : P * G.adjMatrix R = (G.adjMatrix R).submatrix σ id := by
    rw [hP, PEquiv.toMatrix_toPEquiv_mul]
  have h2 : G.adjMatrix R * P = (G.adjMatrix R).submatrix id σ.symm := by
    rw [hP, PEquiv.mul_toMatrix_toPEquiv]
  refine ⟨?_, ?_⟩
  · rw [h1, Matrix.transpose_permMatrix]
    change _ * (σ⁻¹).toPEquiv.toMatrix = _
    rw [PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    simp only [Matrix.submatrix_apply, id, SimpleGraph.adjMatrix_apply]
    rw [x216w7_ite_iff]
    simp only [SimpleGraph.comap_adj]
    rfl
  · rw [h1, h2]
    constructor
    · intro h u v
      have := congrFun (congrFun h u) (σ v)
      simp only [Matrix.submatrix_apply, id, SimpleGraph.adjMatrix_apply, Equiv.symm_apply_apply] at this
      rw [x216w7_ite_iff] at this
      exact this.symm
    · intro h
      ext i j
      simp only [Matrix.submatrix_apply, id, SimpleGraph.adjMatrix_apply]
      rw [x216w7_ite_iff]
      have := h i (σ.symm j)
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
