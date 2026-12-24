import OMAStatements.S_arxiv_2006_04842
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_04842.main := by
  intro c _ hdiv
  obtain ⟨q, hq⟩ := hdiv
  have hrw : (1 + X : ℤ[X]) ^ 7 - (1 + 2 * X) * c = (1 + X) ^ 7 - c - C 2 * (X * c) := by
    rw [show (C 2 : ℤ[X]) = 2 from rfl]; ring
  rw [hrw] at hq
  have hc : ∀ k, k < 6 → ((7 : ℕ).choose k : ℤ) - c.coeff k
      - 2 * (X * c).coeff k = 0 := by
    intro k hk
    have := congrArg (fun p : ℤ[X] => p.coeff k) hq
    simp only [coeff_sub, coeff_C_mul, coeff_one_add_X_pow, coeff_X_pow_mul'] at this
    rw [if_neg (by omega)] at this
    exact_mod_cast this
  have h0 := hc 0 (by norm_num)
  have h1 := hc 1 (by norm_num)
  have h2 := hc 2 (by norm_num)
  have h3 := hc 3 (by norm_num)
  have h4 := hc 4 (by norm_num)
  have h5 := hc 5 (by norm_num)
  simp only [coeff_X_mul, mul_coeff_zero, coeff_X_zero, zero_mul] at h0 h1 h2 h3 h4 h5
  norm_num [Nat.choose] at h0 h1 h2 h3 h4 h5
  have c0 : c.coeff 0 = 1 := by linarith
  have c1 : c.coeff 1 = 5 := by linarith
  have c2 : c.coeff 2 = 11 := by linarith
  have c3 : c.coeff 3 = 13 := by linarith
  have c4 : c.coeff 4 = 9 := by linarith
  have c5 : c.coeff 5 = 3 := by linarith
  have hM : OMA.S_arxiv_2006_04842.matherPoly c =
      X ^ 5 + 5 * X ^ 4 + 11 * X ^ 3 + 26 * X ^ 2 + 18 * X + 6 := by
    simp only [OMA.S_arxiv_2006_04842.matherPoly, OMA.S_arxiv_2006_04842.schubertMult,
      Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, c5]
    norm_num
  refine ⟨hM, ?_⟩
  rw [hM]
  simp only [coeff_add, coeff_X_pow, coeff_ofNat_mul, coeff_X]
  norm_num
