import OMAStatements.S_oeis_a355259_c2
import Mathlib

/-!
Proof of the completing edition of A355259.
Part (ii) differentiates L = log((1 - x)/(1 - 2x)) with Mathlib's chain rule for substitution,
gets L' = 1/((1 - x)(1 - 2x)), reads off [x^j] L = (2^j - 1)/j, and multiplies by the
coefficients C(n+i-1, i) of (1 - x)^(-n). Part (i) is the proof of the former edition now on
upstream main (proofs/oeis-a355259.lean; PRs #53784 by @ivillar, #177818 by @Pascallisch and
PR #247571 by @nlhoahiep), copied with its namespace renamed; (iii) follows from (i) and (ii).
-/

namespace Q5B
open OMA.S_oeis_a355259_c2 PowerSeries

theorem cc_b : constantCoeff (1 - 2 * X : PowerSeries ℚ) = 1 := by simp

theorem geom1 : (mk 1 : PowerSeries ℚ) * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℚ

theorem geom2 : rescale (2:ℚ) (mk 1) * (1 - 2 * X : PowerSeries ℚ) = 1 := by
  have h := congrArg (rescale (2:ℚ)) geom1
  rw [map_mul, map_sub, map_one, rescale_X, show (C (2:ℚ) : PowerSeries ℚ) = 2 from map_ofNat C 2] at h
  exact h

theorem d_a : d⁄dX ℚ (1 - X : PowerSeries ℚ) = -1 := by simp

theorem d_b : d⁄dX ℚ (1 - 2 * X : PowerSeries ℚ) = -2 := by
  rw [map_sub, Derivation.leibniz, show (2:PowerSeries ℚ) = C 2 from (map_ofNat C 2).symm, derivative_C]
  simp
  
theorem dL_mul : d⁄dX ℚ L * ((1 - X) * (1 - 2 * X)) = 1 := by
  set a : PowerSeries ℚ := 1 - X
  set b : PowerSeries ℚ := 1 - 2 * X
  set bi := b⁻¹
  have h2 : b * bi = 1 := PowerSeries.mul_inv_cancel b (by simp [b])
  have hcu : constantCoeff (a * bi - 1) = 0 := by
    simp [a, bi, b]
  have hs : HasSubst (a * bi - 1) := HasSubst.of_constantCoeff_zero' hcu
  set G : PowerSeries ℚ := mk fun n => algebraMap ℚ ℚ ((-1 : ℚ) ^ n)
  have hG : G * (1 + X) = 1 := by
    have h := congrArg (rescale (-1:ℚ)) geom1
    rw [map_mul, map_sub, map_one, rescale_X, map_neg, map_one] at h
    have : G = rescale (-1:ℚ) (mk 1) := by
      ext n; simp [G, coeff_rescale]
    rw [this, show (1 + X : PowerSeries ℚ) = 1 - -1 * X by ring]; exact h
  set Gs : PowerSeries ℚ := G.subst (a * bi - 1)
  have h1 : Gs * (a * bi) = 1 := by
    have h := congrArg (substAlgHom (R := ℚ) hs) hG
    rw [map_mul, map_add, map_one, coe_substAlgHom, subst_X hs] at h
    rw [← h]; ring
  have hL : L = (log ℚ).subst (a * bi - 1) := rfl
  have hdL : d⁄dX ℚ L = Gs * (-bi + 2 * a * bi ^ 2) := by
    rw [hL, derivative_subst hs, deriv_log]
    congr 1
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz, derivative_inv', d_b, d_a]
    simp only [smul_eq_mul]
    ring
  rw [hdL]
  linear_combination (2 * a - b) * h1 + (Gs * a * (-1 + 2 * a * bi) + Gs * a) * h2


noncomputable def S : PowerSeries ℚ := 2 * rescale (2:ℚ) (mk 1) - mk 1

theorem S_mul : S * ((1 - X) * (1 - 2 * X)) = 1 := by
  have h1 := geom1
  have h2 := geom2
  unfold S
  linear_combination (2 * (1 - X)) * h2 - (1 - 2 * X) * h1

theorem dL_eq : d⁄dX ℚ L = S := by
  calc d⁄dX ℚ L = d⁄dX ℚ L * (S * ((1 - X) * (1 - 2 * X))) := by rw [S_mul, mul_one]
    _ = S * (d⁄dX ℚ L * ((1 - X) * (1 - 2 * X))) := by ring
    _ = S := by rw [dL_mul, mul_one]

theorem coeff_S (j : ℕ) : coeff j S = 2 * 2 ^ j - 1 := by
  simp [S]
  rw [show (2 : PowerSeries ℚ) = C 2 from (map_ofNat C 2).symm, coeff_C_mul, coeff_rescale]
  simp

theorem coeffL (j : ℕ) : coeff j L = if j = 0 then 0 else ((2:ℚ) ^ j - 1) / j := by
  rcases j with _ | j
  · simp only [coeff_zero_eq_constantCoeff_apply]
    apply constantCoeff_logOf
    simp
  · rw [if_neg (by omega)]
    have h := coeff_derivative L j
    rw [dL_eq, coeff_S] at h
    have hj : ((j:ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    rw [pow_succ]
    linarith

theorem coeffInv (n i : ℕ) : coeff i (((1 - X : PowerSeries ℚ) ^ n)⁻¹) = ((n + i - 1).choose i : ℚ) := by
  rcases n with _ | d
  · have h1 : (1 : PowerSeries ℚ)⁻¹ = 1 := by
      symm; rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]; simp
    rw [pow_zero, h1]
    rcases i with _ | i
    · simp
    · rw [coeff_one, if_neg (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  · have h : ((1 - X : PowerSeries ℚ) ^ (d + 1))⁻¹ = mk fun n => ((d + n).choose d : ℚ) := by
      symm
      rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
      exact_mod_cast mk_add_choose_mul_one_sub_pow_eq_one ℚ d
    rw [h, coeff_mk, show d + 1 + i - 1 = d + i by omega, Nat.choose_symm_add]

theorem Icc_range (h : ℕ → ℚ) (e : ℕ) : ∑ m ∈ Finset.Icc 1 e, h m = ∑ i ∈ Finset.range e, h (i+1) := by
  induction e with
  | zero => simp
  | succ e ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem A_eq (n k : ℕ) : (A n k : ℚ) = egfArray n k := by
  rw [egfArray, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
    coeffL, if_pos rfl, zero_mul, add_zero, A, Nat.cast_sum, Icc_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [coeffL, if_neg (by omega), coeffInv, show n + (k - (i + 1)) - 1 = n + k - (i + 1) - 1 by omega]
  have hd : (i + 1) ∣ k.factorial := Nat.dvd_factorial (by omega) (by omega)
  have h2 : 1 ≤ 2 ^ (i + 1) := Nat.one_le_two_pow
  push_cast [Nat.cast_div hd (by positivity : ((i + 1 : ℕ) : ℚ) ≠ 0), Nat.cast_sub h2]
  have : ((i:ℚ) + 1) ≠ 0 := by positivity
  field_simp

end Q5B

open Finset Nat Polynomial

/-! Column `k + 1` of the array is a polynomial in `n` of degree at most `k`: with `i = k + 1 - j`,
`C(n + i - 1, i) = n^(i rising) / i!`, so `A(n, k+1) = P_k(n)` for the explicit polynomial
`P_k = Sum_j c_j / i! * ascPochhammer i`. A polynomial of degree `< k + 1` equals its Lagrange
interpolant on the `k + 1` nodes `0, ..., k`, which gives the claim. -/

namespace Q5BAux

open OMA.S_oeis_a355259_c2 Polynomial

noncomputable def P (k : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.Icc 1 (k + 1),
    C ((((k + 1).factorial / j * (2 ^ j - 1) : ℕ) : ℚ) / ((k + 1 - j).factorial : ℚ)) *
      ascPochhammer ℚ (k + 1 - j)

theorem evalP (k n : ℕ) : (P k).eval (n : ℚ) = (A n (k + 1) : ℚ) := by
  unfold P A
  rw [eval_finset_sum, cast_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_Icc] at hj
  rw [eval_mul, eval_C, ascPochhammer_nat_eq_natCast_ascFactorial,
    ascFactorial_eq_factorial_mul_choose']
  rw [show n + (k + 1) - j - 1 = n + (k + 1 - j) - 1 by omega]
  have hf : ((k + 1 - j).factorial : ℚ) ≠ 0 := by positivity
  simp only [cast_mul]
  field_simp

theorem degP (k : ℕ) : (P k).degree < ((range (k + 1)).card : WithBot ℕ) := by
  rw [card_range]
  have h : (P k).natDegree ≤ k := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le _ _).trans ?_
    rw [mem_Icc] at hj
    rw [ascPochhammer_natDegree]
    omega
  exact degree_le_natDegree.trans_lt (by exact_mod_cast lt_succ_of_le h)

theorem solve :
    ∀ k : ℕ, ∀ n : ℕ,
      (Lagrange.interpolate (Finset.range (k + 1)) (Nat.cast (R := ℚ))
        (fun m => (A m (k + 1) : ℚ))).eval (n : ℚ) = (A n (k + 1) : ℚ) := by
  intro k n
  rw [← Lagrange.eq_interpolate_of_eval_eq (r := fun m => (A m (k + 1) : ℚ)) (f := P k) cast_injective.injOn
    (degP k) (fun i _ => evalP k i)]
  exact evalP k n

end Q5BAux

theorem OMA.solution : type_of% @OMA.S_oeis_a355259_c2.main := by
  refine ⟨Q5BAux.solve, Q5B.A_eq, ?_⟩
  intro k n
  have h : (fun m => OMA.S_oeis_a355259_c2.egfArray m (k + 1)) =
      (fun m => (OMA.S_oeis_a355259_c2.A m (k + 1) : ℚ)) := by
    funext m; rw [Q5B.A_eq]
  rw [h, ← Q5B.A_eq]
  exact Q5BAux.solve k n
