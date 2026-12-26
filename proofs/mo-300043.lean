import OMAStatements.S_mo_300043
import Mathlib

namespace OMA_H_S
open OMA.S_mo_300043 CategoryTheory

variable {I : Type} {D : Type} [Fintype I] [Fintype D]

lemma entry [DecidableEq I] (B : Matrix D D ℂ) (σ : Equiv.Perm I) (x z : Word I D) :
    diagonalAction B x (z ∘ σ.symm) = diagonalAction B (x ∘ σ) z := by
  classical
  unfold diagonalAction
  symm
  refine Fintype.sum_equiv σ _ _ (fun i => ?_)
  have h : (∀ j, j ≠ i → (x ∘ σ) j = z j) ↔ (∀ j, j ≠ σ i → x j = (z ∘ σ.symm) j) := by
    constructor
    · intro h j hj
      have := h (σ.symm j) (fun e => hj (by rw [← e]; simp))
      simpa using this
    · intro h j hj
      have := h (σ j) (fun e => hj (σ.injective e))
      simpa using this
  by_cases hc : ∀ j, j ≠ i → (x ∘ σ) j = z j
  · rw [if_pos hc, if_pos (h.mp hc)]; simp
  · rw [if_neg hc, if_neg (fun a => hc (h.mpr a))]

lemma comm [DecidableEq I] [DecidableEq D] (B : Matrix D D ℂ) (σ : Equiv.Perm I) (f : Coeff I D) :
    (diagonalAction B).mulVec (place σ f) = place σ ((diagonalAction B).mulVec f) := by
  classical
  funext x
  change ∑ y, diagonalAction B x y * f (y ∘ σ) = ∑ z, diagonalAction B (x ∘ σ) z * f z
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl D)) _ _ (fun z => ?_)
  have e : (Equiv.arrowCongr σ (Equiv.refl D)) z = z ∘ σ.symm := rfl
  rw [e, entry]
  congr 2
  funext i
  simp

lemma prodchar (G : Type) [Group G] [Finite G] (V W : FDRep ℂ G) [Fintype G] :
    (Nat.card G : ℂ)⁻¹ * ∑ g, W.character g * V.character g⁻¹ =
      Module.finrank ℂ (V ⟶ W) := by
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
    exact_mod_cast Nat.card_pos.ne')
  have h := FDRep.scalar_product_char_eq_finrank_equivariant V W
  simpa [smul_eq_mul, invOf_eq_inv, Nat.card_eq_fintype_card] using h

end OMA_H_S

open OMA.S_mo_300043 OMA_H_S CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_300043.main := by
  classical
  intro I D _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ A
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, permMat, tensorMat, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Function.comp_apply]
  · intro σ
    change LinearMap.trace ℂ (Coeff I D) (place σ) = _
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Word I D))]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change (Pi.single x (1:ℂ) : Coeff I D) (x ∘ σ) = _
    rw [Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  · intro V
    exact prodchar _ V _
  · intro J B
    have h : ∀ σ (v : Coeff I D), v ∈ fixedTensors B → place σ v ∈ fixedTensors B := by
      intro σ v hv
      simp only [fixedTensors, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      intro b
      rw [OMA_H_S.comm, hv b, map_zero]
    exact ⟨h, fun V => prodchar _ V _⟩
