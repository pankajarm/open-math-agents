import OMAStatements.S_mo_427342_c2
import Mathlib

/-!
Proof: `riemannZeta_neg_nat_eq_bernoulli` at `2k - 1` (odd), and the sign from Mathlib's
`hasSum_zeta_nat`: `ζ(2k) = (-1)^(k+1) 2^(2k-1) π^(2k) B_{2k} / (2k)!` is at least its first term `1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_427342_c2.main := by
  intro k hk
  constructor
  · have h := riemannZeta_neg_nat_eq_bernoulli (2 * k - 1)
    have e1 : ((2 * k - 1 : ℕ) : ℂ) = 2 * k - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have e2 : 2 * k - 1 + 1 = 2 * k := by omega
    have e3 : (-1 : ℂ) ^ (2 * k - 1) = -1 := by
      rw [Odd.neg_one_pow]; exact ⟨k - 1, by omega⟩
    rw [e1, e2, e3] at h
    have e4 : (1 - 2 * (k : ℂ)) = -(2 * k - 1) := by ring
    rw [e4, h]
    ring
  · have hk0 : k ≠ 0 := by omega
    have hs := hasSum_zeta_nat hk0
    have h1 : (1 : ℝ) ≤ (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        bernoulli (2 * k) / (2 * k).factorial := by
      have := le_hasSum hs 1 (fun j _ => by positivity)
      simpa using this
    have hpos : 0 < (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) / (2 * k).factorial := by
      have := Real.pi_pos
      positivity
    by_contra hneg
    push Not at hneg
    have : (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        bernoulli (2 * k) / (2 * k).factorial =
        ((-1 : ℝ) ^ (k + 1) * bernoulli (2 * k)) *
          ((2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) / (2 * k).factorial) := by ring
    rw [this] at h1
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg hpos.le]
