import OMAStatements.S_oeis_a190724_c2
import Mathlib

/-! Proof of oeis-a190724-c2. Part (i) is the proof on upstream main (PR #292501 by @mikkolaaks0),
copied with renamed namespaces. Part (ii): the constant term of S is 1 and S^2 = R, so the series
f of A118384 has constant term 0 and satisfies 4x * f = 1 - 3x - S. Writing P for the generating
function of the entry, P * S * (1 - f) = 1, hence S⁻¹ times the sum of f^k over k ≤ n equals
P * (1 - f^(n+1)), and f^(n+1) has no coefficient below x^(n+1). -/

namespace A190724C2

open PowerSeries OMA.S_oeis_a190724_c2


noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem part_one : ∀ n : ℕ, 3 ≤ n →
      (2 * (n : ℚ) ^ 2 + 3 * (n : ℚ)) * a n + (-24 * (n : ℚ) ^ 2 - 30 * (n : ℚ) + 44) * a (n - 1)
        + (74 * (n : ℚ) ^ 2 + 73 * (n : ℚ) - 274) * a (n - 2)
        + (-12 * (n : ℚ) ^ 2 - 6 * (n : ℚ) + 60) * a (n - 3) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have q :
      C 8 * D (D A) * X - C 96 * D (D A) * X ^ 2 + C 296 * D (D A) * X ^ 3
        - C 48 * D (D A) * X ^ 4 + C 20 * D A - C 408 * D A * X + C 1772 * D A * X ^ 2
        - C 360 * D A * X ^ 3 - C 40 * A + C 672 * A * X - C 264 * A * X ^ 2 =
      C 40 := by
    refine mul_left_cancel₀ (a := (-1 + 19 * X - 122 * X ^ 2 + 278 * X ^ 3 - 85 * X ^ 4 + 7 * X ^ 5 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (1 - 7 * X)
      (A * (2 - 24 * X + 74 * X ^ 2 - 12 * X ^ 3) - (1 - 6 * X + X ^ 2))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (-2 * X + 12 * X ^ 2 - 2 * X ^ 3) * h2 + (-5 + 18 * X - X ^ 2) * h
  have c := congrArg (coeff (k + 2)) q
  rcases k with _ | _ | k <;>
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 4 * c


theorem S_sq : S ^ 2 = R := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

theorem S_const : constantCoeff S = 1 := by
  have hR0 : constantCoeff (R - 1) = 0 := by
    rw [R, show (6 : ℚ⟦X⟧) = C 6 from (map_ofNat C 6).symm]
    simp
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' hR0
  have h0 : constantCoeff ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1)) = 0 :=
    constantCoeff_subst_eq_zero hR0 _ (by simp)
  have hsplit : S = 1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1) := by
    rw [S, ← coe_substAlgHom u, map_sub, map_one]; ring
  rw [hsplit, map_add, h0, map_one, add_zero]

theorem S_coeff_one : coeff 1 S = -3 := by
  have h := congrArg (coeff 1) S_sq
  rw [sq, coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons] at h
  simp only [Finset.Nat.antidiagonal_zero, Finset.map_singleton, Finset.sum_singleton,
    Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map, Nat.succ_eq_add_one,
    zero_add, coeff_zero_eq_constantCoeff_apply, S_const] at h
  have hR : coeff 1 R = -6 := by
    rw [R, show (6 : ℚ⟦X⟧) = C 6 from (map_ofNat C 6).symm]
    simp [coeff_X_pow, coeff_one, coeff_C_mul, coeff_X]
  rw [hR] at h
  simp only [Function.Embedding.refl_apply, coeff_zero_eq_constantCoeff_apply, S_const] at h
  linarith

theorem F_const : constantCoeff riordanF = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, riordanF, coeff_mk,
    show (3 : ℚ⟦X⟧) = C 3 from (map_ofNat C 3).symm]
  simp [coeff_one, S_coeff_one, coeff_C_mul, coeff_X]

theorem F_mul : 4 * X * riordanF = 1 - 3 * X - S := by
  ext m
  rcases m with _ | m
  · simp [coeff_one, S_const]
  · rw [mul_assoc, show (4 : ℚ⟦X⟧) = C 4 by simp [map_ofNat], coeff_C_mul, coeff_succ_X_mul,
      riordanF, coeff_mk]
    ring

theorem F_eq : riordanF = X * mk fun p => coeff (p + 1) riordanF := by
  conv_lhs => rw [eq_X_mul_shift_add_const riordanF]
  rw [F_const, map_zero, add_zero]

/-- The generating function of the entry times `S * (1 - f)` is `1`. -/
theorem P_mul :
    ((1 - 6 * X + X ^ 2 + (1 - 7 * X) * S)
      * (2 - 24 * X + 74 * X ^ 2 - 12 * X ^ 3 : PowerSeries ℚ)⁻¹) * S * (1 - riordanF) = 1 := by
  set Q : PowerSeries ℚ := 2 - 24 * X + 74 * X ^ 2 - 12 * X ^ 3 with hQdef
  set N : PowerSeries ℚ := 1 - 6 * X + X ^ 2 + (1 - 7 * X) * S with hN
  have hQ : Q * Q⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hQdef, map_ofNat])
  have hs : S ^ 2 = 1 - 6 * X + X ^ 2 := S_sq
  have h4 := F_mul
  have key : (N * Q⁻¹ * S * (1 - riordanF) - 1) * X * 4 = 0 := by
    linear_combination (-(Q⁻¹ * N * S)) * h4 +
      (Q⁻¹ * N - Q⁻¹ * (1 - 7 * X) ^ 2) * hs + 4 * X * hQ
  have h4ne : (4 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    rw [show (4 : ℚ⟦X⟧) = C 4 from (map_ofNat C 4).symm] at this
    simp at this
  rcases mul_eq_zero.1 key with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h X_ne_zero
  · exact absurd h h4ne

theorem part_two : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), A118384 n k = a n := by
  intro n
  set P : PowerSeries ℚ := (1 - 6 * X + X ^ 2 + (1 - 7 * X) * S)
      * (2 - 24 * X + 74 * X ^ 2 - 12 * X ^ 3 : PowerSeries ℚ)⁻¹ with hP
  have hSS : S * S⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [S_const])
  have hsum : riordanG * ∑ k ∈ Finset.range (n + 1), riordanF ^ k =
      P - P * riordanF ^ (n + 1) := by
    have hg := mul_neg_geom_sum riordanF (n + 1)
    have hPm := P_mul
    rw [← hP] at hPm
    calc riordanG * ∑ k ∈ Finset.range (n + 1), riordanF ^ k
        = (P * S * (1 - riordanF)) * riordanG * ∑ k ∈ Finset.range (n + 1), riordanF ^ k := by
          rw [hPm, one_mul]
      _ = P * (S * S⁻¹) * ((1 - riordanF) * ∑ k ∈ Finset.range (n + 1), riordanF ^ k) := by
          rw [riordanG]; ring
      _ = P - P * riordanF ^ (n + 1) := by rw [hSS, hg]; ring
  have hzero : coeff n (P * riordanF ^ (n + 1)) = 0 := by
    rw [F_eq, mul_pow, ← mul_assoc, mul_comm P, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
  have : ∑ k ∈ Finset.range (n + 1), A118384 n k =
      coeff n (riordanG * ∑ k ∈ Finset.range (n + 1), riordanF ^ k) := by
    simp only [A118384, Finset.mul_sum, map_sum]
  rw [this, hsum, map_sub, hzero, sub_zero]
  rfl

end A190724C2

theorem OMA.solution : type_of% @OMA.S_oeis_a190724_c2.main :=
  ⟨A190724C2.part_one, A190724C2.part_two⟩
