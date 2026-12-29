import OMAStatements.S_mo_148677_c2
import Mathlib

namespace W148677

open Matrix

theorem key {F : Type*} [Field F] {n : ℕ} (G : Matrix (Fin n) (Fin n) F) (hG : IsUnit G)
    (a b : Fin n → F) (i : Fin n) :
    (G *ᵥ (a * b)) i =
      ∑ j, ∑ k, (∑ m, G i m * G⁻¹ m j * G⁻¹ m k) * ((G *ᵥ a) j * (G *ᵥ b) k) := by
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have ha : ∀ m, a m = ∑ j, G⁻¹ m j * (G *ᵥ a) j := by
    intro m
    have : G⁻¹ *ᵥ (G *ᵥ a) = a := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hdet, Matrix.one_mulVec]
    exact (congrFun this m).symm
  have hb : ∀ m, b m = ∑ k, G⁻¹ m k * (G *ᵥ b) k := by
    intro m
    have : G⁻¹ *ᵥ (G *ᵥ b) = b := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hdet, Matrix.one_mulVec]
    exact (congrFun this m).symm
  have lhs : (G *ᵥ (a * b)) i = ∑ m, G i m * (a m * b m) := rfl
  rw [lhs]
  have step : ∀ m, G i m * (a m * b m) =
      ∑ j, ∑ k, G i m * G⁻¹ m j * G⁻¹ m k * ((G *ᵥ a) j * (G *ᵥ b) k) := by
    intro m
    conv_lhs => rw [ha m, hb m]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [Finset.sum_congr rfl fun m _ => step m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]

end W148677

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_148677_c2.main := by
  intro F _ n G hG lam
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  constructor
  · intro h i j k
    have hcol : ∀ j : Fin n, G *ᵥ (G⁻¹.col j) = Pi.single j 1 := by
      intro j
      ext r
      have : (G * G⁻¹) r j = (1 : Matrix (Fin n) (Fin n) F) r j := by
        rw [Matrix.mul_nonsing_inv G hdet]
      simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.one_apply, Pi.single_apply,
        Matrix.col] using this
    have h1 := h (G⁻¹.col j) (G⁻¹.col k) i
    have h2 := W148677.key G hG (G⁻¹.col j) (G⁻¹.col k) i
    rw [hcol, hcol] at h1 h2
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h1 h2
    rw [← h1, h2]
  · intro h a b i
    have : lam = fun i j k => ∑ m, G i m * G⁻¹ m j * G⁻¹ m k := by
      funext i j k; exact h i j k
    rw [this]
    exact W148677.key G hG a b i
