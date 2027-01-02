import OMAStatements.S_mo_487281_c2
import Mathlib

namespace JacobianClass487281

open scoped ContDiff
open OMA.S_mo_487281_c2

lemma J_ne_zero {n : ℕ} (α : Equiv.Perm (Fin n → ℝ)) (hα : α ∈ Diffeo n) (x : Fin n → ℝ) :
    J α x ≠ 0 := by
  have h1 : DifferentiableAt ℝ α (α.symm x) :=
    (hα.1.differentiable (by simp)).differentiableAt
  have h2 : DifferentiableAt ℝ α.symm x :=
    (hα.2.differentiable (by simp)).differentiableAt
  have hcomp : (α : (Fin n → ℝ) → (Fin n → ℝ)) ∘ α.symm = id := by
    funext y; simp
  have hf : (fderiv ℝ α (α.symm x)).comp (fderiv ℝ α.symm x) = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp x h1 h2, hcomp, fderiv_id]
  have hdet := congrArg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => LinearMap.det L.toLinearMap) hf
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, ContinuousLinearMap.coe_id,
    LinearMap.det_id] at hdet
  intro h0
  unfold J at h0
  rw [h0, mul_zero] at hdet
  exact zero_ne_one hdet

/-- Translation by `v`. -/
def transl {n : ℕ} (v : Fin n → ℝ) : Equiv.Perm (Fin n → ℝ) := Equiv.addRight v

lemma transl_mem {n : ℕ} (v : Fin n → ℝ) : transl v ∈ Diffeo n := by
  refine ⟨?_, ?_⟩
  · show ContDiff ℝ ∞ (fun x => x + v)
    exact contDiff_id.add contDiff_const
  · show ContDiff ℝ ∞ (fun x => x - v)
    exact contDiff_id.sub contDiff_const

lemma J_transl {n : ℕ} (v x : Fin n → ℝ) : J (transl v) x = 1 := by
  unfold J
  have : ((transl v).symm : (Fin n → ℝ) → (Fin n → ℝ)) = fun y => y - v := rfl
  rw [this, fderiv_sub_const, fderiv_fun_id]
  simp

/-- Dilation by `2`. -/
noncomputable def dil (n : ℕ) : Equiv.Perm (Fin n → ℝ) where
  toFun x := (2 : ℝ) • x
  invFun x := (1 / 2 : ℝ) • x
  left_inv x := by simp [smul_smul]
  right_inv x := by simp [smul_smul]

lemma dil_mem (n : ℕ) : dil n ∈ Diffeo n := by
  refine ⟨?_, ?_⟩
  · show ContDiff ℝ ∞ (fun x : Fin n → ℝ => (2 : ℝ) • x)
    exact contDiff_id.const_smul _
  · show ContDiff ℝ ∞ (fun x : Fin n → ℝ => (1 / 2 : ℝ) • x)
    exact contDiff_id.const_smul _

lemma J_dil (n : ℕ) (x : Fin n → ℝ) : J (dil n) x = (1 / 2 : ℝ) ^ n := by
  unfold J
  have : ((dil n).symm : (Fin n → ℝ) → (Fin n → ℝ)) =
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := by
    funext y; rfl
  rw [this, ContinuousLinearMap.fderiv, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    ContinuousLinearMap.coe_id, LinearMap.det_id, Module.finrank_fin_fun, mul_one]

end JacobianClass487281

open JacobianClass487281 in
theorem OMA.solution : type_of% @OMA.S_mo_487281_c2.main := by
  intro n hn
  refine ⟨fun α hα x => J_ne_zero α hα x, ?_⟩
  rintro ⟨g, hg0, hg⟩
  have hconst : ∀ x, g x = g 0 := by
    intro x
    have := hg (transl x) (transl_mem x) x
    rw [J_transl, one_mul] at this
    rw [this]
    show g (x - x) = g 0
    simp
  have h := hg (dil n) (dil_mem n) 0
  rw [J_dil, hconst ((dil n).symm 0)] at h
  have h2 : ((1 / 2 : ℝ) ^ n - 1) * g 0 = 0 := by rw [sub_mul, h, one_mul, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · have h4 : (1 / 2 : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  · exact hg0 0 h3
