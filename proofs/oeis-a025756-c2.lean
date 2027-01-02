import OMAStatements.S_oeis_a025756_c2
import Mathlib

/-!
Part (i) is the proof on upstream main (PR #45086, @midnitefox) with renamed namespaces.
Parts (ii) and (iii) are new: B r = Sum_k C(r,k) (-9x)^k satisfies B r * B s = B (r+s)
(Chu-Vandermonde, `Ring.add_choose_eq`) and B 1 = 1 - 9x, so y = B (1/3) is a cube root,
and it is the only one with constant term 1. Then (2+y)(4-2y+y^2) = 9(1-x), and the partial
sums of 4 - 2y + y^2 are 3 times Tani's sums. Part (iv) is (i) rewritten through (iii).
-/

namespace OMA.P_oeis_a025756_c2

open PowerSeries OMA.S_oeis_a025756_c2

theorem part_i : ∀ n : ℕ, 3 ≤ n →
    (n : ℚ)*((n : ℚ)-1)*a n - ((n : ℚ)-1)*(19*(n : ℚ)-36)*a (n-1) +
      9*(11*(n : ℚ)^2-51*(n : ℚ)+60)*a (n-2) -
      9*(3*(n : ℚ)-7)*(3*(n : ℚ)-8)*a (n-3) = 0 := by
  rintro (_ | _ | _ | n) h <;> try omega
  have step (r : ℚ) (j : ℕ) := Ring.choose_smul_choose r (Nat.le_succ j)
  simp at step
  simp [a, d, term, Finset.sum_range_succ]
  grind

noncomputable def B (r : ℚ) : PowerSeries ℚ := PowerSeries.mk fun k => term r k

theorem B_mul (r s : ℚ) : B r * B s = B (r + s) := by
  ext k
  rw [coeff_mul, B, B, B, coeff_mk, term, Ring.add_choose_eq k (Commute.all r s),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hij' : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
  simp only [coeff_mk, term]
  rw [← hij', pow_add]; ring

theorem B_one : B 1 = 1 - C (9 : ℚ) * X := by
  ext k
  rw [B, coeff_mk, term, show (1 : ℚ) = ((1 : ℕ) : ℚ) by simp, Ring.choose_natCast]
  rcases k with _ | _ | k
  · simp
  · simp
  · simp [Nat.choose_eq_zero_of_lt (show 1 < k + 2 by omega)]

theorem cc_B (r : ℚ) : constantCoeff (B r) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, B, coeff_mk, term, Ring.choose_zero_right]; simp

noncomputable def y0 : PowerSeries ℚ := B (1/3)

theorem y0_cube : y0 ^ 3 = 1 - 9 * X := by
  rw [y0, pow_succ, pow_two, B_mul, B_mul, ← map_ofNat C 9, ← B_one]; norm_num

theorem y0_sq : y0 ^ 2 = B (2/3) := by
  rw [y0, pow_two, B_mul]; norm_num

theorem unique_root (y : PowerSeries ℚ) (h0 : constantCoeff y = 1) (h3 : y ^ 3 = 1 - 9 * X) :
    y = y0 := by
  have hne : y ^ 2 + y * y0 + y0 ^ 2 ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [map_add, map_mul, map_pow, h0, y0, cc_B] at this
    norm_num at this
  have hprod : (y - y0) * (y ^ 2 + y * y0 + y0 ^ 2) = 0 := by
    have : (y - y0) * (y ^ 2 + y * y0 + y0 ^ 2) = y ^ 3 - y0 ^ 3 := by ring
    rw [this, h3, y0_cube, sub_self]
  rcases mul_eq_zero.1 hprod with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hne

theorem cc_ofNat (m : ℕ) [m.AtLeastTwo] :
    constantCoeff (OfNat.ofNat m : PowerSeries ℚ) = OfNat.ofNat m := by
  rw [← map_ofNat C m, constantCoeff_C]

noncomputable def S : PowerSeries ℚ := PowerSeries.mk a

theorem a_zero : a 0 = 1 := by
  simp [a, d, term]; norm_num

theorem a_succ (n : ℕ) : 3 * (a (n + 1) - a n) = d (n + 1) := by
  simp only [a, Finset.sum_range_succ _ (n + 1)]; ring

theorem key : C (3 : ℚ) * ((1 - X) * S) = C (4 : ℚ) - C (2 : ℚ) * y0 + y0 ^ 2 := by
  ext n
  rw [y0_sq]
  rcases n with _ | n
  · simp [S, y0, B, term, a_zero, coeff_zero_eq_constantCoeff_apply]
    norm_num
  · have h := a_succ n
    simp only [d, term] at h
    simp only [sub_mul, one_mul, mul_sub, map_sub, map_add, coeff_C_mul, S, y0, B, coeff_mk,
      coeff_succ_X_mul, coeff_C]
    simp only [← mul_assoc, term]
    simp only [one_div] at h
    simp
    linear_combination h

theorem S_mul : S * (2 + y0) = 3 := by
  have h1 : (3 * ((1 - X) * S)) * (2 + y0) = 9 * (1 - X) := by
    rw [← map_ofNat C 3, key, map_ofNat C 4, map_ofNat C 2]
    have : (4 - 2 * y0 + y0 ^ 2) * (2 + y0) = 8 + y0 ^ 3 := by ring
    rw [this, y0_cube]; ring
  have hX : (1 - X : PowerSeries ℚ) ≠ 0 := by
    intro h; have := congrArg constantCoeff h; simp at this
  have : (1 - X : PowerSeries ℚ) * (3 * (S * (2 + y0)) - 9) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hX
  · have h' : (3 : PowerSeries ℚ) * (S * (2 + y0) - 3) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h3 | h3
    · exact absurd h3 (by
        intro h4; have := congrArg constantCoeff h4; rw [cc_ofNat, map_zero] at this; norm_num at this)
    · exact sub_eq_zero.1 h3

theorem vatalan_eq (y : PowerSeries ℚ) (h0 : constantCoeff y = 1) (h3 : y ^ 3 = 1 - 9 * X)
    (n : ℕ) : vatalan y n = a n := by
  rw [unique_root y h0 h3, vatalan]
  have hc : constantCoeff (2 + y0) ≠ 0 := by
    rw [map_add, cc_ofNat, y0, cc_B]; norm_num
  have : 3 * (2 + y0)⁻¹ = S := ((PowerSeries.eq_mul_inv_iff_mul_eq hc).2 S_mul).symm
  rw [this, S, coeff_mk]

end OMA.P_oeis_a025756_c2

open OMA.P_oeis_a025756_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a025756_c2.main := by
  refine ⟨part_i, ⟨y0, cc_B _, y0_cube⟩, vatalan_eq, fun y h0 h3 n hn => ?_⟩
  simp only [vatalan_eq y h0 h3]
  exact part_i n hn
