import OMAStatements.S_mo_88159_c2
import Mathlib

namespace W88159

open MvPolynomial OMA.S_mo_88159_c2

lemma pderiv_r2 {k : ℕ} (i : Fin k) : pderiv i (r2 k) = C 2 * X i := by
  classical
  unfold r2
  rw [map_sum]
  have h : ∀ j : Fin k, pderiv i (X j ^ 2 : MvPolynomial (Fin k) ℝ) =
      if i = j then C 2 * X i else 0 := by
    intro j
    rw [pderiv_pow, pderiv_X]
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same, if_true, mul_one]
      simp only [map_ofNat]
      ring
    · rw [Pi.single_eq_of_ne' hij, if_neg hij, mul_zero]
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma dd_r2_mul {k : ℕ} (i : Fin k) (P : MvPolynomial (Fin k) ℝ) :
    pderiv i (pderiv i (r2 k * P)) =
      C 2 * P + C 4 * (X i * pderiv i P) + r2 k * pderiv i (pderiv i P) := by
  rw [pderiv_mul, pderiv_r2, map_add, pderiv_mul, pderiv_mul, pderiv_C, pderiv_X_self,
    pderiv_mul, pderiv_r2]
  simp only [map_ofNat]
  ring

lemma lap_r2_mul {k : ℕ} (P : MvPolynomial (Fin k) ℝ) :
    lap (r2 k * P) = r2 k * lap P + C 4 * euler P + C (2 * (k : ℝ)) * P := by
  unfold lap euler
  simp only [dd_r2_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [map_mul, map_ofNat, map_natCast]
  ring

lemma euler_r2_mul {k : ℕ} (P : MvPolynomial (Fin k) ℝ) :
    euler (r2 k * P) = r2 k * euler P + C 2 * (r2 k * P) := by
  unfold euler
  have h : ∀ i : Fin k, X i * pderiv i (r2 k * P) =
      r2 k * (X i * pderiv i P) + C 2 * (X i ^ 2 * P) := by
    intro i
    rw [pderiv_mul, pderiv_r2]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rfl

lemma euler_pow_mul {k : ℕ} (d : ℕ) (P : MvPolynomial (Fin k) ℝ)
    (hP : euler P = C (d : ℝ) * P) (m : ℕ) :
    euler (r2 k ^ m * P) = C (2 * (m : ℝ) + d) * (r2 k ^ m * P) := by
  induction m with
  | zero => simp [hP]
  | succ m ih =>
    rw [pow_succ', mul_assoc, euler_r2_mul, ih]
    simp only [map_add, map_mul, map_ofNat, map_natCast, Nat.cast_add, Nat.cast_one, map_one]
    ring

lemma euler_hom {k : ℕ} (d : ℕ) (P : MvPolynomial (Fin k) ℝ) (h : P.IsHomogeneous d) :
    euler P = C (d : ℝ) * P := by
  unfold euler
  rw [h.sum_X_mul_pderiv, nsmul_eq_mul, map_natCast]

end W88159

open MvPolynomial OMA.S_mo_88159_c2 W88159 in
theorem OMA.solution : type_of% @OMA.S_mo_88159_c2.main := by
  intro k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P
    rw [lap_r2_mul]
    ring
  · intro P
    rw [euler_r2_mul]
    ring
  · intro d P h
    exact euler_hom d P h
  · intro d m P h hl
    have he := euler_hom d P h
    induction m with
    | zero =>
      rw [pow_one, lap_r2_mul, hl, he]
      simp only [map_add, map_mul, map_sub, map_ofNat, map_natCast, Nat.cast_zero, map_one,
        map_zero]
      ring
    | succ m ih =>
      rw [pow_succ', mul_assoc, lap_r2_mul, ih, euler_pow_mul d P he]
      simp only [map_add, map_mul, map_sub, map_ofNat, map_natCast, Nat.cast_add, Nat.cast_one,
        map_one]
      ring
