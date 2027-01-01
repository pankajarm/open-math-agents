import OMAStatements.S_arxiv_2102_08353_c2
import Mathlib

namespace WE04C

open Polynomial OMA.S_arxiv_2102_08353_c2

theorem eig (j : ℕ) (hj : j ≤ 4) : L (h j) = C (1 - (j : ℝ) / 2) * h j := by
  interval_cases j <;> apply Polynomial.funext <;> intro r <;>
    simp [L, h, derivative_mul] <;> ring

theorem coeff_L (p : ℝ[X]) :
    (L p).coeff p.natDegree = (1 - (p.natDegree : ℝ) / 2) * p.leadingCoeff := by
  set d := p.natDegree with hd
  have h2 : (derivative (derivative p)).coeff d = 0 := by
    rw [coeff_derivative, coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < d + 1 + 1)]
    simp
  have hm : (C (1 / 2 : ℝ) * X * derivative p).coeff d = (1 / 2) * (d * p.leadingCoeff) := by
    rw [mul_assoc, coeff_C_mul]
    congr 1
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · rw [h0, mul_comm, coeff_mul_X_zero]
      simp
    · obtain ⟨k, hk⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      rw [hk, mul_comm, coeff_mul_X, coeff_derivative, ← hk, leadingCoeff, ← hd]
      push_cast [hk]
      ring
  simp only [L, coeff_add, coeff_sub, h2, hm, leadingCoeff, ← hd]
  ring

theorem spec (p : ℝ[X]) (μ : ℝ) (hp : p ≠ 0) (h : L p = C μ * p) :
    μ = 1 - (p.natDegree : ℝ) / 2 := by
  have h1 := coeff_L p
  rw [h, coeff_C_mul] at h1
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  rw [leadingCoeff] at hl
  exact mul_right_cancel₀ hl (by rw [h1, leadingCoeff])

end WE04C

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_08353_c2.main :=
  ⟨WE04C.eig, WE04C.spec⟩
