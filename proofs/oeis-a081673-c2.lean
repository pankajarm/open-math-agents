import OMAStatements.S_oeis_a081673_c2

/-! Part (i) is the proof on upstream main (proofs/oeis-a081673.lean, @gabriellignelli, PR #271475,
golfed from @MMexicann, PR #36312, with the certificate of @eliayousf, PR #29614), copied with the
namespace renamed. Part (ii) expands the product of the two series termwise; part (iii) reads the
differential equation coefficientwise: n! times its n-th coefficient is Mathar recursion at n + 4. -/


namespace OMA.S_oeis_a081673_c2

open Finset

private def q0 (n j : ℕ) : ℤ := (n.choose (2 * j) : ℤ) * ((2 * j).choose j : ℤ)

private def q1 (n : ℕ) : ℤ := ∑ j ∈ range (n / 2 + 1), q0 n j

private theorem q2 {n j : ℕ} (h : n < 2 * j) : q0 n j = 0 := by
  simp [q0, Nat.choose_eq_zero_of_lt h]

private theorem q3 {n m : ℕ} (h : n < m) : q1 n = ∑ j ∈ range m, q0 n j := by
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  simp only [mem_range, not_lt] at hj
  exact q2 (by omega)

private theorem q4 (n : ℕ) : a n = 3 ^ n - 1 + q1 n := rfl

private theorem q5 (n j : ℕ) :
    ((n : ℤ) + 1) * q0 n j = ((n : ℤ) + 1 - 2 * (j : ℤ)) * q0 (n + 1) j := by
  by_cases h : 2 * j ≤ n + 1
  · have hh : (n.choose (2 * j) : ℤ) * ((n : ℤ) + 1) =
        ((n + 1).choose (2 * j) : ℤ) * ((n + 1 - 2 * j : ℕ) : ℤ) := by
      exact_mod_cast Nat.choose_mul_succ_eq n (2 * j)
    push_cast [Nat.cast_sub h] at hh
    unfold q0
    linear_combination ((2 * j).choose j : ℤ) * hh
  · rw [q2 (by omega : n < 2 * j), q2 (by omega : n + 1 < 2 * j)]
    simp

private theorem q6 (n j : ℕ) :
    ((n : ℤ) + 1) * (n.choose j : ℤ) = ((n + 1).choose (j + 1) : ℤ) * ((j : ℤ) + 1) := by
  exact_mod_cast Nat.add_one_mul_choose_eq n j

private theorem q7 (n j : ℕ) :
    ((n : ℤ) + 2) * ((n : ℤ) + 1) * q0 n j =
      ((j : ℤ) + 1) ^ 2 * q0 (n + 2) (j + 1) := by
  have hrow1 := q6 n (2 * j)
  have hrow2 := q6 (n + 1) (2 * j + 1)
  have hmiddle1 := q6 (2 * j) j
  rw [Nat.choose_symm_half] at hmiddle1
  have hmiddle2 := q6 (2 * j + 1) j
  push_cast at hrow1 hrow2 hmiddle1 hmiddle2
  unfold q0
  rw [show 2 * (j + 1) = 2 * j + 2 by omega]
  linear_combination ((2 * j).choose j : ℤ) *
      (((n : ℤ) + 2) * hrow1 + (2 * (j : ℤ) + 1) * hrow2) +
    ((n + 2).choose (2 * j + 2) : ℤ) *
      ((2 * (j : ℤ) + 2) * hmiddle1 + ((j : ℤ) + 1) * hmiddle2)

private theorem q8 (n j : ℕ) :
    ((n : ℤ) + 2) * (((n : ℤ) + 2) * q0 (n + 2) j -
      (2 * ((n : ℤ) + 2) - 1) * q0 (n + 1) j -
      3 * ((n : ℤ) + 1) * q0 n j) =
    4 * ((j : ℤ) ^ 2 * q0 (n + 2) j - ((j : ℤ) + 1) ^ 2 * q0 (n + 2) (j + 1)) := by
  have hup := q5 (n + 1) j
  have hlow := q5 n j
  push_cast at hup
  linear_combination -((n : ℤ) + 2 + 2 * (j : ℤ)) * hup +
    ((n : ℤ) + 2) * hlow - 4 * q7 n j

private theorem q9 (n : ℕ) :
    ((n : ℤ) + 2) * q1 (n + 2) -
      (2 * ((n : ℤ) + 2) - 1) * q1 (n + 1) -
      3 * ((n : ℤ) + 1) * q1 n = 0 := by
  let boundary (j : ℕ) : ℤ := (j : ℤ) ^ 2 * q0 (n + 2) j
  apply mul_left_cancel₀ (show (n : ℤ) + 2 ≠ 0 by omega)
  rw [mul_zero]
  calc
    _ = ∑ j ∈ range (n + 3), ((n : ℤ) + 2) * (((n : ℤ) + 2) * q0 (n + 2) j -
        (2 * ((n : ℤ) + 2) - 1) * q0 (n + 1) j - 3 * ((n : ℤ) + 1) * q0 n j) := by
      simp (disch := omega) only [q3 (m := n + 3), mul_sub, mul_sum, sum_sub_distrib]
    _ = 4 * (∑ j ∈ range (n + 3), (boundary j - boundary (j + 1))) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by
        simpa only [boundary, Nat.cast_add, Nat.cast_one] using q8 n j
    _ = 0 := by
      rw [sum_range_sub']
      simp [boundary, q2 (by omega : n + 2 < 2 * (n + 3))]


theorem partI : ∀ n : ℕ, 4 ≤ n →
      (n:ℤ)*(2*(n:ℤ)-7)*a n+(-12*(n:ℤ)^2+50*(n:ℤ)-33)*a (n-1)
        +(16*(n:ℤ)^2-76*(n:ℤ)+87)*a (n-2)+3*(4*(n:ℤ)^2-22*(n:ℤ)+27)*a (n-3)
        -9*(2*(n:ℤ)-5)*((n:ℤ)-3)*a (n-4)=0 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
  simp only [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
    show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega, q4,
    Nat.cast_add, Nat.cast_ofNat, pow_add]
  have hhigh := q9 (k + 2)
  have hmid := q9 (k + 1)
  have hlow := q9 k
  push_cast at hhigh hmid
  linear_combination (2 * ((k : ℤ) + 4) - 7) * hhigh +
    (26 - 8 * ((k : ℤ) + 4)) * hmid + 3 * (2 * ((k : ℤ) + 4) - 5) * hlow

open PowerSeries

theorem coeffJ (k : ℕ) : coeff k (rescale (2 : ℚ) besselI0) =
    if Even k then 1 / ((k / 2).factorial : ℚ) ^ 2 else 0 := by
  rw [coeff_rescale, besselI0, coeff_mk]
  split_ifs
  · rw [← mul_div_assoc, ← mul_pow]; norm_num
  · simp

theorem term (n k : ℕ) (hk : k ≤ n) :
    (n.factorial : ℚ) * ((if Even k then 1 / ((k / 2).factorial : ℚ) ^ 2 else 0) *
      (1 / ((n - k).factorial : ℚ))) =
      if Even k then ((n.choose k : ℚ) * ((k.choose (k / 2) : ℕ) : ℚ)) else 0 := by
  split_ifs with he
  · obtain ⟨j, rfl⟩ := he
    have hj : (j + j) / 2 = j := by omega
    rw [hj]
    have h1 : ((n.choose (j + j) : ℕ) : ℚ) * ((j + j).factorial : ℚ) * ((n - (j + j)).factorial : ℚ)
        = n.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    have h2 : (((j + j).choose j : ℕ) : ℚ) * (j.factorial : ℚ) * ((j + j - j).factorial : ℚ)
        = (j + j).factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
    rw [show j + j - j = j by omega] at h2
    rw [← h1, ← h2]
    have : (j.factorial : ℚ) ≠ 0 := by positivity
    have : ((n - (j + j)).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  · simp

theorem partII : ∀ n : ℕ, (a n : ℚ) = (n.factorial : ℚ) * coeff n egf := by
  intro n
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have hprod : (n.factorial : ℚ) * coeff n (exp ℚ * rescale (2 : ℚ) besselI0) =
      ∑ j ∈ range (n / 2 + 1), ((n.choose (2 * j) : ℕ) : ℚ) * (((2 * j).choose j : ℕ) : ℚ) := by
    rw [mul_comm (exp ℚ), coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => coeff i (rescale (2 : ℚ) besselI0) * coeff k (exp ℚ)), mul_sum]
    simp only [coeffJ, coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
    rw [sum_congr rfl (fun k hk => term n k (by simp at hk; omega)), ← sum_filter]
    symm
    refine sum_nbij' (fun j => 2 * j) (fun k => k / 2) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp at hj ⊢; omega
    · intro k hk; simp at hk ⊢; omega
    · intro j _; simp
    · intro k hk; simp at hk; obtain ⟨hk1, i, rfl⟩ := hk; omega
    · intro j _; simp [show 2 * j / 2 = j by omega]
  have hsplit : coeff n egf = 3 ^ n * (1 / (n.factorial : ℚ)) - 1 / (n.factorial : ℚ) +
      coeff n (exp ℚ * rescale (2 : ℚ) besselI0) := by
    simp [egf, mul_sub, coeff_rescale, coeff_exp]
    ring
  rw [hsplit, mul_add, hprod, a]
  push_cast
  field_simp

theorem hd (f : ℚ⟦X⟧) (s : ℕ → ℚ) (h : ∀ m, coeff m f = s m / m.factorial) :
    ∀ m, coeff m (d⁄dX ℚ f) = s (m + 1) / m.factorial := by
  intro m
  rw [coeff_derivative, h, Nat.factorial_succ]
  push_cast
  field_simp

theorem partIII :
    (let A := egf
     let A1 := d⁄dX ℚ A
     let A2 := d⁄dX ℚ A1
     let A3 := d⁄dX ℚ A2
     let A4 := d⁄dX ℚ A3
     let A5 := d⁄dX ℚ A4
     let A6 := d⁄dX ℚ A5;
     -27 * A + (-63 * X + 9) * A1 + (-18 * X ^ 2 + 42 * X + 39) * A2 +
       (12 * X ^ 2 + 68 * X - 25) * A3 + (16 * X ^ 2 - 58 * X + 4) * A4 +
       (-12 * X ^ 2 + 11 * X) * A5 + 2 * X ^ 2 * A6 = 0) := by
  intro A A1 A2 A3 A4 A5 A6
  have c0 : ∀ m, coeff m A = (a m : ℚ) / m.factorial := fun m => by
    rw [partII m]; field_simp; rfl
  have c1 : ∀ m, coeff m A1 = (a (m + 1) : ℚ) / m.factorial := hd A _ c0
  have c2 : ∀ m, coeff m A2 = (a (m + 2) : ℚ) / m.factorial := hd A1 _ c1
  have c3 : ∀ m, coeff m A3 = (a (m + 3) : ℚ) / m.factorial := hd A2 _ c2
  have c4 : ∀ m, coeff m A4 = (a (m + 4) : ℚ) / m.factorial := hd A3 _ c3
  have c5 : ∀ m, coeff m A5 = (a (m + 5) : ℚ) / m.factorial := hd A4 _ c4
  have c6 : ∀ m, coeff m A6 = (a (m + 6) : ℚ) / m.factorial := hd A5 _ c5
  clear_value A A1 A2 A3 A4 A5 A6
  have hC : ∀ (k : ℕ) [k.AtLeastTwo] (f : ℚ⟦X⟧) (n : ℕ),
      coeff n ((OfNat.ofNat k : ℚ⟦X⟧) * f) = (OfNat.ofNat k : ℚ) * coeff n f := by
    intro k _ f n
    rw [← map_ofNat (C (R := ℚ)) k, coeff_C_mul]
  ext n
  have hM := congrArg (Int.cast : ℤ → ℚ) (partI (n + 4) (by omega))
  simp only [show n + 4 - 1 = n + 3 by omega, show n + 4 - 2 = n + 2 by omega,
    show n + 4 - 3 = n + 1 by omega, show n + 4 - 4 = n by omega] at hM
  push_cast at hM
  rcases n with _ | _ | m
  · simp [-coeff_zero_eq_constantCoeff, add_mul, sub_mul, mul_assoc, hC, coeff_X_pow_mul', coeff_zero_X_mul, c0, c1, c2, c3, c4]
    field_simp
    linear_combination hM
  · simp [add_mul, sub_mul, mul_assoc, hC, coeff_X_pow_mul', coeff_succ_X_mul, c0, c1, c2, c3, c4, c5, c6]
    field_simp
    linear_combination hM
  · simp [add_mul, sub_mul, mul_assoc, hC, coeff_X_pow_mul', coeff_succ_X_mul, c0, c1, c2, c3, c4, c5, c6, Nat.factorial_succ]
    push_cast
    field_simp
    push_cast at hM ⊢
    linear_combination hM

end OMA.S_oeis_a081673_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a081673_c2.main :=
  ⟨OMA.S_oeis_a081673_c2.partI, OMA.S_oeis_a081673_c2.partII, OMA.S_oeis_a081673_c2.partIII⟩
