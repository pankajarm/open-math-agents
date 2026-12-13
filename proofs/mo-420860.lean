import OMAStatements.S_mo_420860
import Mathlib

-- Credit: @pankajarm

namespace X213w1F

lemma det_tri (m f : ℕ)
    (L : ((Fin m → ℝ) × (Fin f → ℝ)) →ₗ[ℝ] ((Fin m → ℝ) × (Fin f → ℝ)))
    (A : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (D : (Fin f → ℝ) →ₗ[ℝ] (Fin f → ℝ))
    (h1 : ∀ v, (L v).1 = A v.1) (h2 : ∀ k, L (0, k) = (0, D k)) :
    LinearMap.det L = LinearMap.det A * LinearMap.det D := by
  classical
  let b₁ := Pi.basisFun ℝ (Fin m)
  let b₂ := Pi.basisFun ℝ (Fin f)
  let C : Matrix (Fin f) (Fin m) ℝ := Matrix.of fun i j => (L (b₁ j, 0)).2 i
  have hM : LinearMap.toMatrix (b₁.prod b₂) (b₁.prod b₂) L =
      Matrix.fromBlocks (LinearMap.toMatrix b₁ b₁ A) 0 C (LinearMap.toMatrix b₂ b₂ D) := by
    ext (i | i) (j | j)
    · simp only [LinearMap.toMatrix_apply, Module.Basis.prod_repr_inl,
        Matrix.fromBlocks_apply₁₁]
      rw [Module.Basis.prod_apply, h1]
      simp
    · simp only [LinearMap.toMatrix_apply, Module.Basis.prod_repr_inl, Matrix.fromBlocks_apply₁₂]
      rw [Module.Basis.prod_apply]
      simp [h2]
    · simp only [LinearMap.toMatrix_apply, Module.Basis.prod_repr_inr, Matrix.fromBlocks_apply₂₁]
      rw [Module.Basis.prod_apply]
      simp [C, b₂]
    · simp only [LinearMap.toMatrix_apply, Module.Basis.prod_repr_inr, Matrix.fromBlocks_apply₂₂]
      rw [Module.Basis.prod_apply]
      simp [h2]
  rw [← LinearMap.det_toMatrix (b₁.prod b₂), hM, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

lemma part_one (m f : ℕ)
    (ψ : (Fin m → ℝ) → (Fin m → ℝ))
    (g : (Fin m → ℝ) → (Fin f → ℝ) → (Fin f → ℝ))
    (x : Fin m → ℝ) (y : Fin f → ℝ)
    (L : ((Fin m → ℝ) × (Fin f → ℝ)) →L[ℝ] ((Fin m → ℝ) × (Fin f → ℝ)))
    (A : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (D : (Fin f → ℝ) →L[ℝ] (Fin f → ℝ))
    (hL : HasFDerivAt (fun p : (Fin m → ℝ) × (Fin f → ℝ) => (ψ p.1, g p.1 p.2)) L (x, y))
    (hA : HasFDerivAt ψ A x) (hD : HasFDerivAt (g x) D y) :
    LinearMap.det L.toLinearMap = LinearMap.det A.toLinearMap * LinearMap.det D.toLinearMap := by
  apply det_tri
  · intro v
    have e1 : HasFDerivAt (fun p : (Fin m → ℝ) × (Fin f → ℝ) => ψ p.1)
        ((ContinuousLinearMap.fst ℝ _ _).comp L) (x, y) := hL.fst
    have e2 : HasFDerivAt (fun p : (Fin m → ℝ) × (Fin f → ℝ) => ψ p.1)
        (A.comp (ContinuousLinearMap.fst ℝ _ _)) (x, y) := hA.comp (x, y) hasFDerivAt_fst
    have := congrArg (fun T => T v) (e1.unique e2)
    simpa using this
  · intro k
    have hin : HasFDerivAt (fun k : Fin f → ℝ => (x, k)) (ContinuousLinearMap.inr ℝ _ _) y :=
      (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
    have e1 : HasFDerivAt (fun k : Fin f → ℝ => (ψ x, g x k)) (L.comp
        (ContinuousLinearMap.inr ℝ _ _)) y := hL.comp y hin
    have e2 : HasFDerivAt (fun k : Fin f → ℝ => (ψ x, g x k))
        ((0 : (Fin f → ℝ) →L[ℝ] (Fin m → ℝ)).prod D) y :=
      (hasFDerivAt_const (ψ x) y).prodMk hD
    have := congrArg (fun T => T k) (e1.unique e2)
    simpa using this

end X213w1F

theorem OMA.solution : type_of% @OMA.S_mo_420860.main := by
  refine ⟨X213w1F.part_one, ?_⟩
  intro m f ι ψ g x y L A D hL hA hD
  have h := fun i => X213w1F.part_one m f (ψ i) (g i) (x i) (y i) (L i) (A i) (D i)
    (hL i) (hA i) (hD i)
  refine ⟨fun ⟨ha, hd⟩ i => ?_, fun ⟨ha, hl⟩ i => ?_, fun ⟨hl, hd⟩ i => ?_⟩
  · rw [h i]; exact mul_pos (ha i) (hd i)
  · have := hl i; rw [h i] at this; exact pos_of_mul_pos_right this (ha i).le
  · have := hl i; rw [h i] at this; exact pos_of_mul_pos_left this (hd i).le
