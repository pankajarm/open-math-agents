import OMAStatements.S_mo_350709
import Mathlib

-- Credit: @pankajarm

theorem OMA.S_mo_350709.projMulVec {n : ℕ} (w x : Fin n → ℝ) :
    (1 - Matrix.vecMulVec w w).mulVec x = x - (w ⬝ᵥ x) • w := by
  ext i
  simp [Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, mul_comm]

theorem OMA.S_mo_350709.sol350 : ∀ (n : ℕ) (l w v : Fin n → ℝ) (μ : ℝ),
    w ⬝ᵥ w = 1 → v ⬝ᵥ v = 1 → μ ≠ 0 → (∀ i, l i ≠ μ) →
    ((1 - Matrix.vecMulVec w w) * Matrix.diagonal l * (1 - Matrix.vecMulVec w w)).mulVec v = μ • v →
    (∑ i, w i ^ 2 / (l i - μ) = 0 ∧
      ∀ i, v i ^ 2 = (w i / (l i - μ)) ^ 2 / ∑ k, (w k / (l k - μ)) ^ 2) := by
  intro n l w v μ hw hv hμ hl h
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, OMA.S_mo_350709.projMulVec,
    OMA.S_mo_350709.projMulVec] at h
  set y := (Matrix.diagonal l).mulVec (v - (w ⬝ᵥ v) • w) with hy
  -- w ⬝ᵥ (y - (w ⬝ᵥ y) • w) = 0
  have hwv : w ⬝ᵥ v = 0 := by
    have := congrArg (fun z => w ⬝ᵥ z) h
    simp only [dotProduct_sub, dotProduct_smul, hw, smul_eq_mul, mul_one, sub_self] at this
    rcases mul_eq_zero.mp this.symm with h1 | h1
    · exact absurd h1 hμ
    · exact h1
  rw [hwv, zero_smul, sub_zero] at hy
  set c := w ⬝ᵥ y with hc
  have hcomp : ∀ i, v i = c * (w i / (l i - μ)) := by
    intro i
    have := congrFun h i
    simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal] at this
    have hne : l i - μ ≠ 0 := sub_ne_zero.mpr (hl i)
    field_simp
    linarith
  have hS : (∑ k, (w k / (l k - μ)) ^ 2) * c ^ 2 = 1 := by
    rw [← hv, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcomp k]; ring
  have hc0 : c ≠ 0 := by rintro h0; rw [h0] at hS; simp at hS
  refine ⟨?_, ?_⟩
  · have : c * ∑ i, w i ^ 2 / (l i - μ) = 0 := by
      rw [← hwv, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcomp k]; ring
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hc0
    · exact h1
  · intro i
    have hS0 : (∑ k, (w k / (l k - μ)) ^ 2) ≠ 0 := by
      rintro h0; rw [h0] at hS; simp at hS
    rw [hcomp i, eq_div_iff hS0]
    linear_combination (w i / (l i - μ)) ^ 2 * hS

theorem OMA.solution : type_of% @OMA.S_mo_350709.main := OMA.S_mo_350709.sol350
