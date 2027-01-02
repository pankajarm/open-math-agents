import OMAStatements.S_mo_104250_c2
import Mathlib
-- No part of the parent's merged proof (PR #283402) is reused.

open scoped TensorProduct

namespace Q104250c2

variable {V : Type} [AddCommGroup V] [Module ℝ V]

lemma decomp (z : ℂ) (v : V) :
    z ⊗ₜ[ℝ] v = z.re • ((1 : ℂ) ⊗ₜ[ℝ] v) + z.im • (Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] v)) := by
  rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul',
    ← TensorProduct.add_tmul]
  congr 1
  apply Complex.ext <;> simp

lemma formula (J : V →ₗ[ℝ] V) (L : (ℂ ⊗[ℝ] V) →ₗ[ℝ] (ℂ ⊗[ℝ] V))
    (h1 : ∀ v : V, L ((1 : ℂ) ⊗ₜ v) = (1 : ℂ) ⊗ₜ J v)
    (h2 : ∀ w : ℂ ⊗[ℝ] V, L (Complex.I • w) = -(Complex.I • L w)) (z : ℂ) (v : V) :
    L (z ⊗ₜ v) = (starRingEnd ℂ z) ⊗ₜ J v := by
  rw [decomp z v, decomp (starRingEnd ℂ z) (J v), map_add, map_smul, map_smul, h2, h1]
  simp only [Complex.conj_re, Complex.conj_im, neg_smul, smul_neg]

noncomputable def L0 (J : V →ₗ[ℝ] V) : (ℂ ⊗[ℝ] V) →ₗ[ℝ] (ℂ ⊗[ℝ] V) :=
  TensorProduct.map (Complex.conjAe.toLinearMap) J

lemma L0_tmul (J : V →ₗ[ℝ] V) (z : ℂ) (v : V) :
    L0 J (z ⊗ₜ v) = (starRingEnd ℂ z) ⊗ₜ J v := by
  simp [L0, TensorProduct.map_tmul]

lemma L0_anti (J : V →ₗ[ℝ] V) (w : ℂ ⊗[ℝ] V) :
    L0 J (Complex.I • w) = -(Complex.I • L0 J w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    rw [TensorProduct.smul_tmul', L0_tmul, L0_tmul, TensorProduct.smul_tmul',
      ← TensorProduct.neg_tmul]
    congr 1
    simp [smul_eq_mul]
  | add x y hx hy =>
    rw [smul_add, map_add, hx, hy, map_add, smul_add, neg_add]

lemma sq (J : V →ₗ[ℝ] V) (hJ : ∀ v : V, J (J v) = -v) (L : (ℂ ⊗[ℝ] V) →ₗ[ℝ] (ℂ ⊗[ℝ] V))
    (h1 : ∀ v : V, L ((1 : ℂ) ⊗ₜ v) = (1 : ℂ) ⊗ₜ J v)
    (h2 : ∀ w : ℂ ⊗[ℝ] V, L (Complex.I • w) = -(Complex.I • L w)) (w : ℂ ⊗[ℝ] V) :
    L (L w) = -w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    rw [formula J L h1 h2, formula J L h1 h2, hJ, TensorProduct.tmul_neg]
    simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, neg_add]

end Q104250c2

open Q104250c2 in
theorem OMA.solution : type_of% @OMA.S_mo_104250_c2.main := by
  intro V _ _ J hJ
  refine ⟨⟨L0 J, ⟨fun v => by rw [L0_tmul]; simp, L0_anti J⟩, ?_⟩, ?_⟩
  · rintro L ⟨h1, h2⟩
    apply TensorProduct.ext'
    intro z v
    rw [formula J L h1 h2, L0_tmul]
  · intro L h1 h2
    have hs := sq J hJ L h1 h2
    refine ⟨hs, fun w => ?_, fun w => ?_, fun w => ?_⟩
    · rw [h2, hs]; simp [smul_smul]
    · rw [h2, smul_neg]
    · rw [h2]
