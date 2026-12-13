import OMAStatements.S_mo_487134
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_487134.sym_part (n : ℕ) (p : MvPolynomial (Fin n) ℤ)
    (τ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename τ (∑ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ p) =
      ∑ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ p := by
  rw [map_sum]
  simp only [MvPolynomial.rename_rename]
  have : ∀ σ : Equiv.Perm (Fin n), (⇑τ ∘ ⇑σ) = ⇑(τ * σ) := fun σ => rfl
  simp only [this]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => MvPolynomial.rename σ p)

theorem OMA.S_mo_487134.vdm_part (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i) :
          MvPolynomial (Fin n) ℤ) =
      ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) ℤ) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i) := by
  rw [← Matrix.det_vandermonde (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ))]
  rw [AlgHom.map_det]
  have : (MvPolynomial.rename (R := ℤ) σ).mapMatrix
      (Matrix.vandermonde (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ))) =
      (Matrix.vandermonde (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ))).submatrix
        σ id := by
    ext i j
    simp [Matrix.vandermonde]
  rw [this, Matrix.det_permute]

theorem OMA.solution : type_of% @OMA.S_mo_487134.main := by
  intro n
  exact ⟨OMA.S_mo_487134.sym_part n, OMA.S_mo_487134.vdm_part n⟩
