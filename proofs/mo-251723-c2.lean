import OMAStatements.S_mo_251723_c2
import Mathlib

namespace CT251723
open OMA.S_mo_251723_c2 Polynomial TensorProduct ComplexConjugate

lemma conj_charpoly : (Complex.conjAe.toLinearMap : ℂ →ₗ[ℝ] ℂ).charpoly = X ^ 2 - 1 := by
  rw [← LinearMap.charpoly_toMatrix _ Complex.basisOneI, Matrix.charpoly_fin_two]
  have := Complex.toMatrix_conjAe
  rw [this]
  simp [Matrix.trace_fin_two]
  ring

lemma conjL_coe (b : Module.Basis (Fin 2) ℝ ℂ) (h : ∀ z ∈ lattice b, conj z ∈ lattice b) (x : lattice b) :
    ((conjL b h x : lattice b) : ℂ) = conj (x : ℂ) := rfl

noncomputable def A (b : Module.Basis (Fin 2) ℝ ℂ) (h : ∀ z ∈ lattice b, conj z ∈ lattice b) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  LinearMap.toMatrix (b.restrictScalars ℤ) (b.restrictScalars ℤ) (conjL b h)

lemma A_map (b : Module.Basis (Fin 2) ℝ ℂ) (h : ∀ z ∈ lattice b, conj z ∈ lattice b) :
    (A b h).map (Int.castRingHom ℝ) = LinearMap.toMatrix b b Complex.conjAe.toLinearMap := by
  ext i j
  have := Module.Basis.restrictScalars_repr_apply ℤ b (conjL b h (b.restrictScalars ℤ j)) i
  simp only [A, Matrix.map_apply, LinearMap.toMatrix_apply]
  rw [show (Int.castRingHom ℝ) = algebraMap ℤ ℝ from rfl, this]
  rw [conjL_coe]; simp

lemma A_charpoly (b : Module.Basis (Fin 2) ℝ ℂ) (h : ∀ z ∈ lattice b, conj z ∈ lattice b) :
    (A b h).charpoly = X ^ 2 - 1 := by
  apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
  rw [← Matrix.charpoly_map, A_map, LinearMap.charpoly_toMatrix, conj_charpoly]
  simp

lemma A_det (b : Module.Basis (Fin 2) ℝ ℂ) (h : ∀ z ∈ lattice b, conj z ∈ lattice b) :
    (A b h).det = -1 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, A_charpoly]
  simp

lemma conj_b (b : Module.Basis (Fin 2) ℝ ℂ) (h : ∀ z ∈ lattice b, conj z ∈ lattice b) (j : Fin 2) :
    conj (b j) = ∑ i, ((A b h i j : ℤ) : ℂ) * b i := by
  have h1 := b.sum_repr (conj (b j))
  have h2 : ∀ i, b.repr (conj (b j)) i = ((A b h i j : ℤ) : ℝ) := by
    intro i
    have := congrFun (congrFun (A_map b h) i) j
    rw [LinearMap.toMatrix_apply] at this
    exact this.symm
  rw [← h1]
  simp [h2]

end CT251723

open OMA.S_mo_251723_c2 CT251723 Polynomial TensorProduct ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_251723_c2.main := by
  intro b h
  refine ⟨⟨A b h, A_charpoly b h, A_det b h, ?_⟩, ?_⟩
  · intro N x hN
    congr 1
    simp only [Fin.sum_univ_two, map_add, map_mul, map_div₀, conj_b b h, Matrix.mulVec, dotProduct]
    simp
    ring
  · intro ℓ _
    have hc : (conjT ℓ b h).charpoly = X ^ 2 - 1 := by
      unfold conjT
      rw [LinearMap.charpoly_baseChange, ← LinearMap.charpoly_toMatrix _ (b.restrictScalars ℤ)]
      change Polynomial.map _ (A b h).charpoly = _
      rw [A_charpoly]; simp
    have hr : Module.finrank ℤ_[ℓ] (Tate ℓ b) = 2 := by
      rw [Module.finrank_baseChange, Module.finrank_eq_card_basis (b.restrictScalars ℤ)]
      simp
    refine ⟨hr, hc, ?_, ?_⟩
    · rw [LinearMap.det_eq_sign_charpoly_coeff, hc, hr]; simp
    · unfold conjT
      rw [← LinearMap.baseChange_comp]
      have : conjL b h ∘ₗ conjL b h = LinearMap.id := by
        ext x; simp [conjL_coe]
      rw [this, LinearMap.baseChange_id]
