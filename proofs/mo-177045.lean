import OMAStatements.S_mo_177045
import Mathlib


namespace OMA.W212_177045

theorem key (k l : ℕ) (N : Matrix (Fin l) (Fin l) ℂ) (hN : N.det ≠ 0) (I : Fin k ↪ Fin l) :
    ∃ J : Fin k ↪ Fin l, ((N.submatrix id I).submatrix J id).det ≠ 0 := by
  classical
  set P : Matrix (Fin l) (Fin k) ℂ := N.submatrix id I with hP
  have hu : IsUnit N := (Matrix.isUnit_iff_isUnit_det N).2 (isUnit_iff_ne_zero.2 hN)
  have hspan : Submodule.span ℂ (Set.range P.row) = ⊤ := by
    rw [← range_vecMulLinear, LinearMap.range_eq_top]
    intro w
    refine ⟨Matrix.vecMul (Function.extend I w 0) N⁻¹, ?_⟩
    have h1 : Matrix.vecMul (Matrix.vecMul (Function.extend I w 0) N⁻¹) N
        = Function.extend I w 0 := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det N).1 hu),
        Matrix.vecMul_one]
    funext j
    have h2 := congrFun h1 (I j)
    rw [I.injective.extend_apply] at h2
    rw [← h2]
    simp [Matrix.vecMul, dotProduct, hP]
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℂ P.row
  have : Fintype κ := Fintype.ofInjective a ha
  have hsp' : ⊤ ≤ Submodule.span ℂ (Set.range (P.row ∘ a)) := by rw [hsp, hspan]
  let b := Module.Basis.mk hli hsp'
  have hcard : Fintype.card κ = k := by
    have := Module.finrank_eq_card_basis b
    simpa using this.symm
  let e : Fin k ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨a ∘ e, ha.comp e.injective⟩, ?_⟩
  have hli2 : LinearIndependent ℂ ((P.submatrix (a ∘ e) id).row) := by
    have := hli.comp e e.injective
    exact this
  have hU := Matrix.linearIndependent_rows_iff_isUnit.1 hli2
  have := (Matrix.isUnit_iff_isUnit_det _).1 hU
  exact this.ne_zero

end OMA.W212_177045

theorem OMA.solution : type_of% @OMA.S_mo_177045.main := by
  intro m n k l _ M R C I h
  obtain ⟨J, hJ⟩ := OMA.W212_177045.key k l (M.submatrix R C) h I
  exact ⟨J, hJ⟩

