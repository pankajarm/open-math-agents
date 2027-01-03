import OMAStatements.S_oeis_a189176_c2

/-!
Proof of OMA.S_oeis_a189176_c2.main.
Credit: @pankajarm (corrected edition oeis-a189176-c2).
The differential-equation derivation of Mathar's recurrence from the algebraic equation
`2 * X * (1 - 4 * X) * G = 1 - 5 * X + 4 * X^2 - (1 - 5 * X) * S` is adapted from
`proofs/oeis-a189176.lean` on upstream main by @ivillar (PR 49040; parent statement PR 17526 by
@ivillar) as shortened by @jacksundaynature (PR 131742).
-/

namespace OMA.P_oeis_a189176_c2

open OMA.S_oeis_a189176_c2 PowerSeries

private lemma constantCoeff_sqrtOneSubFourX : constantCoeff sqrtOneSubFourX = 1 := by
  simp [sqrtOneSubFourX]

private lemma sqrtOneSubFourX_sq : sqrtOneSubFourX ^ 2 = 1 - 4 * X := by
  ext n
  rw [sq, coeff_mul, map_sub, coeff_one, show (4 : ℚ⟦X⟧) * X = C 4 * X by rw [map_ofNat],
    coeff_C_mul, coeff_X]
  cases n with
  | zero =>
    simp [sqrtOneSubFourX]
  | succ m =>
    cases m with
    | zero =>
      simp [sqrtOneSubFourX, Finset.Nat.sum_antidiagonal_succ, catalan_zero]
      ring
    | succ k =>
      have hcat : (catalan (k + 1) : ℚ) =
          ∑ i ∈ Finset.HasAntidiagonal.antidiagonal k, (catalan i.1 : ℚ) * (catalan i.2 : ℚ) := by
        have hnat := catalan_succ' k
        have hcast : ((catalan (k + 1) : ℕ) : ℚ) =
            ((∑ i ∈ Finset.HasAntidiagonal.antidiagonal k, catalan i.1 * catalan i.2 : ℕ) : ℚ) := by
          exact_mod_cast hnat
        simpa [Nat.cast_sum, Nat.cast_mul] using hcast
      have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 2),
            coeff p.1 sqrtOneSubFourX * coeff p.2 sqrtOneSubFourX =
          -4 * (catalan (k + 1) : ℚ) +
          4 * ∑ i ∈ Finset.HasAntidiagonal.antidiagonal k, (catalan i.1 : ℚ) * (catalan i.2 : ℚ) := by
        rw [Finset.Nat.sum_antidiagonal_succ]
        have h0 : coeff 0 sqrtOneSubFourX * coeff (k + 2) sqrtOneSubFourX =
            -2 * (catalan (k + 1) : ℚ) := by
          simp [sqrtOneSubFourX]
        have hlast : coeff (k + 2) sqrtOneSubFourX * coeff 0 sqrtOneSubFourX =
            -2 * (catalan (k + 1) : ℚ) := by
          simp [sqrtOneSubFourX]
        have hmid : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
              coeff (p.1 + 1) sqrtOneSubFourX * coeff (p.2 + 1) sqrtOneSubFourX =
            4 * ∑ i ∈ Finset.HasAntidiagonal.antidiagonal k, (catalan i.1 : ℚ) * (catalan i.2 : ℚ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [sqrtOneSubFourX, coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ite_false, Nat.add_sub_cancel]
          ring
        have hshift : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
              coeff (p.1 + 1) sqrtOneSubFourX * coeff p.2 sqrtOneSubFourX =
            coeff (k + 2) sqrtOneSubFourX * coeff 0 sqrtOneSubFourX +
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
              coeff (p.1 + 1) sqrtOneSubFourX * coeff (p.2 + 1) sqrtOneSubFourX := by
          rw [Finset.Nat.sum_antidiagonal_succ']
        rw [h0, hshift, hlast, hmid]
        ring
      rw [hsum, ← hcat]
      simp

private lemma isUnit_sqrtOneSubFourX : IsUnit sqrtOneSubFourX := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_sqrtOneSubFourX]
  exact isUnit_one

private lemma constantCoeff_riordanF : constantCoeff riordanF = 0 := by
  simp [riordanF, constantCoeff_sqrtOneSubFourX]

private lemma riordanF_eq_X_mul : ∃ q : ℚ⟦X⟧, riordanF = X * q := by
  have h := PowerSeries.X_dvd_iff.mpr constantCoeff_riordanF
  exact h

private lemma coeff_X_pow_mul_zero {k n : ℕ} (hkn : n < k) (r : ℚ⟦X⟧) :
    coeff n (X ^ k * r) = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    cases n with
    | zero =>
      rw [pow_succ', mul_assoc, coeff_zero_X_mul]
    | succ n =>
      rw [pow_succ', mul_assoc, coeff_succ_X_mul]
      exact ih (by omega)

private lemma coeff_riordanF_pow_eq_zero {k n : ℕ} (hkn : n < k) :
    coeff n (riordanG * riordanF ^ k) = 0 := by
  obtain ⟨q, hq⟩ := riordanF_eq_X_mul
  rw [hq, mul_pow, ← mul_assoc, mul_comm riordanG (X ^ k), mul_assoc]
  exact coeff_X_pow_mul_zero hkn _

private lemma aGF_mul_one_sub_riordanF : aGF * (1 - riordanF) = riordanG := by
  ext n
  let P : ℚ⟦X⟧ := riordanG * ∑ k ∈ Finset.range (n + 1), riordanF ^ k
  have hcoeff_eq : ∀ m ≤ n, coeff m aGF = coeff m P := by
    intro m hm
    simp only [aGF, coeff_mk, a, riordanT, P, Finset.mul_sum, map_sum]
    have hsub : Finset.range (m + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (Nat.succ_le_succ hm)
    rw [← Finset.sum_subset hsub]
    intro k hk hkm
    simp only [Finset.mem_range, not_lt] at hkm
    exact coeff_riordanF_pow_eq_zero (by omega)
  have hmul_eq : coeff n (aGF * (1 - riordanF)) = coeff n (P * (1 - riordanF)) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 : p.1 ≤ n := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      omega
    rw [hcoeff_eq p.1 hp1]
  have hgeom : P * (1 - riordanF) = riordanG - riordanG * riordanF ^ (n + 1) := by
    simp only [P, mul_assoc]
    rw [geom_sum_mul_neg, mul_sub, mul_one]
  rw [hmul_eq, hgeom, map_sub, coeff_riordanF_pow_eq_zero (Nat.lt_succ_self n), sub_zero]

private lemma aGF_alg_eq :
    2 * X * (1 - 4 * X) * aGF =
      1 - 5 * X + 4 * X ^ 2 - (1 - 5 * X) * sqrtOneSubFourX := by
  set S : ℚ⟦X⟧ := sqrtOneSubFourX
  have hS2 : S ^ 2 = 1 - 4 * X := sqrtOneSubFourX_sq
  have hSinv : S * Ring.inverse S = 1 := Ring.mul_inverse_cancel S isUnit_sqrtOneSubFourX
  have hSg : S * riordanG = S + X := by
    simp only [riordanG, S, mul_add, mul_one]
    rw [mul_left_comm, hSinv, mul_one]
  have h2f : 2 * (1 - riordanF) = 1 + S := by
    simp only [riordanF, S]
    have h2C : (2 : ℚ⟦X⟧) * C (1 / 2 : ℚ) = 1 := by
      rw [show (2 : ℚ⟦X⟧) = C 2 by rw [map_ofNat], ← map_mul]
      norm_num
    linear_combination -(1 - S) * h2C
  have h1 : 2 * (aGF * (1 - riordanF)) = 2 * riordanG :=
    congrArg (2 * ·) aGF_mul_one_sub_riordanF
  have h2 : S * (1 + S) * aGF = 2 * (S + X) := by
    linear_combination S * h1 - S * aGF * h2f + 2 * hSg
  have h3 : 2 * (2 * X * (1 - 4 * X) * aGF) =
      2 * (1 - 5 * X + 4 * X ^ 2 - (1 - 5 * X) * S) := by
    linear_combination (S - S ^ 2) * h2 + ((S ^ 2 - 4 * X) * aGF + 2 * (1 - X - S)) * hS2
  have h2ne : (2 : ℚ⟦X⟧) ≠ 0 := fun h => by
    simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h
  exact mul_left_cancel₀ h2ne h3

private lemma recurrence_ge_three :
    ∀ n : ℕ, 3 ≤ n →
      ((n : ℚ) + 1) * a n + 3 * (1 - 3 * (n : ℚ)) * a (n - 1) +
        10 * (2 * (n : ℚ) - 3) * a (n - 2) = 0 := by
  intro n hn
  set S : ℚ⟦X⟧ := sqrtOneSubFourX
  set G : ℚ⟦X⟧ := aGF
  have h1 : S ^ 2 = 1 - 4 * X := sqrtOneSubFourX_sq
  have h2 : 2 * X * (1 - 4 * X) * G = 1 - 5 * X + 4 * X ^ 2 - (1 - 5 * X) * S := aGF_alg_eq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (4 * X ^ 2 - 32 * X ^ 3 + 64 * X ^ 4) * G =
      2 * X - 18 * X ^ 2 + 48 * X ^ 3 - 32 * X ^ 4 + (-2 * X + 18 * X ^ 2 - 40 * X ^ 3) * S := by
    linear_combination (2 * X - 8 * X ^ 2) * h2
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X - 9 * X ^ 2 + 20 * X ^ 3) + G * (1 - 6 * X + 10 * X ^ 2) =
      1 - 2 * X - 5 * X ^ 2 :=
    mul_left_cancel₀
      (show (X ^ 2 * (-16 + 192 * X - 768 * X ^ 2 + 1024 * X ^ 3) : ℚ⟦X⟧) ≠ 0 from
        mul_ne_zero (pow_ne_zero _ X_ne_zero)
          (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h))
      (by
        linear_combination (-4 * X + 52 * X ^ 2 - 224 * X ^ 3 + 320 * X ^ 4) * e2 -
          (-4 + 96 * X - 600 * X ^ 2 + 1120 * X ^ 3) * hD +
          (4 * X ^ 2 - 72 * X ^ 3 + 484 * X ^ 4 - 1440 * X ^ 5 + 1600 * X ^ 6) *
            (S * e1 - 2 * d⁄dX ℚ S * h1))
  have hc := congrArg (coeff (m + 3)) h
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative,
    ← map_ofNat (C : ℚ →+* _)] at hc
  have hG : ∀ k : ℕ, coeff k G = a k := fun k => by simp [G, aGF]
  simp only [hG] at hc
  have hm1 : m + 3 - 1 = m + 2 := by omega
  have hm2 : m + 3 - 2 = m + 1 := by omega
  rw [hm1, hm2]
  push_cast
  linarith

private lemma recurrence_at_two :
    ((2 : ℚ) + 1) * a 2 + 3 * (1 - 3 * (2 : ℚ)) * a 1 +
      10 * (2 * (2 : ℚ) - 3) * a 0 = -5 := by
  have h : C (2 : ℚ) * (aGF * X) - C (8 : ℚ) * (aGF * X * X) =
      1 - C (5 : ℚ) * X + C (4 : ℚ) * (X * X) - sqrtOneSubFourX +
        C (5 : ℚ) * (sqrtOneSubFourX * X) := by
    have h0 := aGF_alg_eq
    simp only [map_ofNat]
    linear_combination h0
  have hcat2 : catalan 2 = 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, catalan_succ', Finset.Nat.sum_antidiagonal_succ]
    simp [catalan_zero, catalan_one]
  have hS0 : coeff 0 sqrtOneSubFourX = 1 := by simp [sqrtOneSubFourX]
  have hS1 : coeff 1 sqrtOneSubFourX = -2 := by simp [sqrtOneSubFourX, catalan_zero]
  have hS2 : coeff 2 sqrtOneSubFourX = -2 := by simp [sqrtOneSubFourX, catalan_one]
  have hS3 : coeff 3 sqrtOneSubFourX = -4 := by simp [sqrtOneSubFourX, hcat2]; norm_num
  have hG : ∀ k : ℕ, coeff k aGF = a k := fun k => by simp [aGF]
  have c1 := congrArg (coeff 1) h
  have c2 := congrArg (coeff 2) h
  have c3 := congrArg (coeff 3) h
  simp only [map_sub, map_add, coeff_C_mul, coeff_succ_mul_X, coeff_zero_mul_X,
    coeff_X, coeff_one, hG, hS0, hS1, hS2, hS3] at c1 c2 c3
  norm_num at c1 c2 c3
  linarith

end OMA.P_oeis_a189176_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a189176_c2.main :=
  ⟨⟨OMA.P_oeis_a189176_c2.sqrtOneSubFourX_sq,
    OMA.P_oeis_a189176_c2.constantCoeff_sqrtOneSubFourX⟩,
   OMA.P_oeis_a189176_c2.aGF_mul_one_sub_riordanF,
   OMA.P_oeis_a189176_c2.recurrence_ge_three,
   OMA.P_oeis_a189176_c2.recurrence_at_two⟩
