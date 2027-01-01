import OMAStatements.S_mo_355340_c2
import Mathlib

open Matrix OMA.S_mo_355340_c2

namespace SteadyProof

theorem eig_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' A) 0 ↔ A.det = 0 := by
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero, ne_eq, LinearMap.ker_eq_bot',
    ← exists_mulVec_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨v, hv, h0⟩
    exact ⟨v, h0, by simpa [Matrix.toLin'_apply] using hv⟩
  · rintro ⟨v, h0, hv⟩
    exact ⟨v, by simpa [Matrix.toLin'_apply] using hv, h0⟩

theorem steady_const {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0)
    (u : ℝ → ℝ → (Fin n → ℝ)) (hu : SteadySolution A u) (t x y : ℝ) : u t x = u t y := by
  obtain ⟨hc, hd, he⟩ := hu
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)
  have hdt : ∀ s z, deriv (fun r => u r z) s = 0 := by
    intro s z
    have : (fun r => u r z) = fun _ => u 0 z := funext fun r => hc r z
    rw [this, deriv_const]
  have hz : ∀ z, deriv (u t) z = 0 := by
    intro z
    have h := he t z
    rw [hdt, zero_add] at h
    have := (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
    exact this (by rw [h, Matrix.mulVec_zero])
  exact is_const_of_deriv_eq_zero (hd t) hz x y

theorem steady_of_kernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (hv : A *ᵥ v = 0) :
    SteadySolution A (fun _ x => x • v) := by
  refine ⟨fun _ _ => rfl, fun _ => (differentiable_id.smul_const v), fun t x => ?_⟩
  have h1 : deriv (fun x : ℝ => x • v) x = v := by
    rw [deriv_smul_const differentiableAt_id, deriv_id'', one_smul]
  simp only [deriv_const, zero_add]
  rw [h1, hv]

end SteadyProof

theorem OMA.solution : type_of% @OMA.S_mo_355340_c2.main := by
  intro n A
  refine ⟨by rw [SteadyProof.eig_iff], ⟨SteadyProof.steady_const A, fun h => ?_⟩⟩
  intro hA
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr hA
  have := h _ (SteadyProof.steady_of_kernel A v hv) 0 0 1
  apply hv0
  simpa using this.symm
