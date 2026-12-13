import OMAStatements.S_mo_188685
import Mathlib
-- Credit: @pankajarm

open MvPolynomial

theorem x188_lin {R : Type} [CommRing R] (a b : R) :
    (C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) R).IsHomogeneous 1 := by
  apply IsHomogeneous.add
  · simpa using (isHomogeneous_C (Fin 2) a).mul (isHomogeneous_X R (0 : Fin 2))
  · simpa using (isHomogeneous_C (Fin 2) b).mul (isHomogeneous_X R (1 : Fin 2))

theorem x188_hom {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (d : ℕ)
    (P : MvPolynomial (Fin 2) R) (hP : P.IsHomogeneous d) :
    (OMA.S_mo_188685.matSubst M P).IsHomogeneous d := by
  have hg : ∀ i : Fin 2, (![C (M 0 0) * X 0 + C (M 0 1) * X 1,
      C (M 1 0) * X 0 + C (M 1 1) * X 1] i : MvPolynomial (Fin 2) R).IsHomogeneous 1 := by
    rw [Fin.forall_fin_two]
    exact ⟨x188_lin _ _, x188_lin _ _⟩
  have h := hP.aeval _ hg
  rw [one_mul] at h
  exact h

theorem x188_one {R : Type} [CommRing R] :
    OMA.S_mo_188685.matSubst (1 : Matrix (Fin 2) (Fin 2) R) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [OMA.S_mo_188685.matSubst]

theorem x188_mul {R : Type} [CommRing R] (M₁ M₂ : Matrix (Fin 2) (Fin 2) R) :
    OMA.S_mo_188685.matSubst (M₁ * M₂) =
      (OMA.S_mo_188685.matSubst M₂).comp (OMA.S_mo_188685.matSubst M₁) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
  · simp [OMA.S_mo_188685.matSubst, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul,
      algebraMap_eq]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_188685.main := by
  intro R _
  refine ⟨fun M d P hP => x188_hom M d P hP, fun P => ?_, fun M₁ M₂ P => ?_⟩
  · rw [x188_one]; rfl
  · rw [x188_mul]; rfl
