import OMAStatements.S_mo_62719
import Mathlib

namespace OMA.P62719
open Matrix

theorem tr_dot {k : ℕ} (J : Matrix (Fin k) (Fin k) ℝ) (v w : Fin k → ℝ) :
    (J *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Jᵀ *ᵥ w) := by
  rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]

theorem quad {k : ℕ} (g J : Matrix (Fin k) (Fin k) ℝ) (hJ : Jᵀ = -J) (c : ℝ)
    (v : Fin k → ℝ) :
    star v ⬝ᵥ ((g + c • (g * J - J * g)) *ᵥ v) =
      ((1 + c • J) *ᵥ v) ⬝ᵥ (g *ᵥ ((1 + c • J) *ᵥ v)) -
        ((c • J) *ᵥ v) ⬝ᵥ (g *ᵥ ((c • J) *ᵥ v)) := by
  have h1 : (J *ᵥ v) ⬝ᵥ (g *ᵥ v) = - (v ⬝ᵥ ((J * g) *ᵥ v)) := by
    rw [tr_dot, hJ, ← mulVec_mulVec, neg_mulVec, dotProduct_neg]
  simp only [star_trivial, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, mulVec_add,
    mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_sub, h1, ← mulVec_mulVec]
  ring

end OMA.P62719

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_62719.main := by
  intro n g J hg hJ hJJ c
  have hgT : gᵀ = g := by
    have := hg.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hsym : (g + c • (g * J - J * g)).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    simp only [transpose_add, transpose_smul, transpose_sub, transpose_mul, hgT, hJ, neg_mul,
      mul_neg]
    abel_nf
  rw [posDef_iff_dotProduct_mulVec]
  simp only [hsym, true_and, OMA.P62719.quad g J hJ c, sub_pos]
