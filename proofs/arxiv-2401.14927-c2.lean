import OMAStatements.S_arxiv_2401_14927_c2
import Mathlib

namespace EulerAlex

open Polynomial OMA.S_arxiv_2401_14927_c2

lemma eval_det {m : ℕ} (L : Matrix (Fin m) (Fin m) ℤ) (t : ℚ) :
    (((L.map C + (X : ℤ[X]) • L.transpose.map C).det).map (Int.castRingHom ℚ)).eval t =
      (L.map (Int.cast : ℤ → ℚ) + t • (L.map (Int.cast : ℤ → ℚ)).transpose).det := by
  rw [← coe_mapRingHom, ← coe_evalRingHom, RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp

lemma degLe {m : ℕ} (L : Matrix (Fin m) (Fin m) ℤ) :
    ((L.map C + (X : ℤ[X]) • L.transpose.map C).det).natDegree ≤ m := by
  have h := Polynomial.natDegree_det_X_add_C_le L.transpose L
  rw [add_comm]
  simpa using h

lemma palin {m : ℕ} (L : Matrix (Fin m) (Fin m) ℤ) :
    ((L.map C + (X : ℤ[X]) • L.transpose.map C).det).reflect m =
      (L.map C + (X : ℤ[X]) • L.transpose.map C).det := by
  set P := (L.map C + (X : ℤ[X]) • L.transpose.map C).det with hP
  have hinj : Function.Injective (Polynomial.map (Int.castRingHom ℚ)) :=
    Polynomial.map_injective _ Int.cast_injective
  apply hinj
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s := {x : ℚ | x ≠ 0})
  · intro t (ht : t ≠ 0)
    have hd : (P.map (Int.castRingHom ℚ)).natDegree ≤ m :=
      (Polynomial.natDegree_map_le).trans (degLe L)
    have : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
    have h1 := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℚ) t⁻¹ m
      (P.map (Int.castRingHom ℚ)) hd
    rw [invOf_eq_inv, inv_inv] at h1
    simp only [Polynomial.eval₂_id] at h1
    have h2 : ((P.reflect m).map (Int.castRingHom ℚ)).eval t =
        t ^ m * (P.map (Int.castRingHom ℚ)).eval t⁻¹ := by
      rw [← h1, ← Polynomial.reflect_map]
      have : t ^ m * t⁻¹ ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht, one_pow]
      linear_combination (-1 : ℚ) * (eval t (reflect m (P.map (Int.castRingHom ℚ)))) * this
    change eval t _ = eval t _
    rw [h2, hP, eval_det, eval_det]
    have h3 := Matrix.det_smul ((L.map (Int.cast : ℤ → ℚ)) +
      t⁻¹ • (L.map (Int.cast : ℤ → ℚ)).transpose) t
    rw [Fintype.card_fin] at h3
    rw [← h3, smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul, ← Matrix.det_transpose]
    congr 1
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_transpose, add_comm]
  · exact (Set.finite_singleton (0 : ℚ)).infinite_compl

/-- two vertices -/
lemma poly1 (L : Matrix (Fin 1) (Fin 1) ℤ) :
    (L.map C + (X : ℤ[X]) • L.transpose.map C).det = C (L 0 0) + C (L 0 0) * X := by
  simp [Matrix.det_fin_one]; ring

lemma poly2 (L : Matrix (Fin 2) (Fin 2) ℤ) :
    (L.map C + (X : ℤ[X]) • L.transpose.map C).det =
      C (L 0 0 * L 1 1 - L 0 1 * L 1 0) +
      C (2 * (L 0 0 * L 1 1) - L 0 1 * L 0 1 - L 1 0 * L 1 0) * X +
      C (L 0 0 * L 1 1 - L 0 1 * L 1 0) * X ^ 2 := by
  simp [Matrix.det_fin_two]; ring

def dA (L : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  L 0 0 * L 1 1 * L 2 2 - L 0 0 * L 1 2 * L 2 1 - L 0 1 * L 1 0 * L 2 2
    + L 0 1 * L 1 2 * L 2 0 + L 0 2 * L 1 0 * L 2 1 - L 0 2 * L 1 1 * L 2 0

def dB (L : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  3 * (L 0 0 * L 1 1 * L 2 2)
    - (L 0 0 * L 1 2 * L 2 1 + L 0 0 * L 1 2 * L 1 2 + L 0 0 * L 2 1 * L 2 1)
    - (L 0 1 * L 1 0 * L 2 2 + L 0 1 * L 0 1 * L 2 2 + L 1 0 * L 1 0 * L 2 2)
    - (L 0 2 * L 1 1 * L 2 0 + L 0 2 * L 1 1 * L 0 2 + L 2 0 * L 1 1 * L 2 0)
    + (L 1 0 * L 1 2 * L 2 0 + L 0 1 * L 2 1 * L 2 0 + L 0 1 * L 1 2 * L 0 2)
    + (L 2 0 * L 1 0 * L 2 1 + L 0 2 * L 0 1 * L 2 1 + L 0 2 * L 1 0 * L 1 2)

lemma poly3 (L : Matrix (Fin 3) (Fin 3) ℤ) :
    (L.map C + (X : ℤ[X]) • L.transpose.map C).det =
      C (dA L) + C (dB L) * X + C (dB L) * X ^ 2 + C (dA L) * X ^ 3 := by
  simp [Matrix.det_fin_three, dA, dB]; ring

lemma ineqs3 (A : Fin 4 → Fin 4 → ℕ) (h : Eulerian A) :
    0 ≤ dA (reducedLaplacian A) ∧ dA (reducedLaplacian A) ≤ dB (reducedLaplacian A) := by
  have hb : ∀ v, ∑ w, (A v w : ℤ) = ∑ w, (A w v : ℤ) := fun v => by exact_mod_cast h v
  have b1 := hb 1
  have b2 := hb 2
  have b3 := hb 3
  simp only [Fin.sum_univ_four] at b1 b2 b3
  have l00 : reducedLaplacian A 0 0 = A 1 0 + A 1 2 + A 1 3 := by
    change (∑ w : Fin 4, (A 1 w : ℤ)) - A 1 1 = _
    rw [Fin.sum_univ_four]; ring
  have l01 : reducedLaplacian A 0 1 = - A 1 2 := by
    change (0 : ℤ) - A 1 2 = _
    ring
  have l02 : reducedLaplacian A 0 2 = - A 1 3 := by
    change (0 : ℤ) - A 1 3 = _
    ring
  have l10 : reducedLaplacian A 1 0 = - A 2 1 := by
    change (0 : ℤ) - A 2 1 = _
    ring
  have l11 : reducedLaplacian A 1 1 = A 2 0 + A 2 1 + A 2 3 := by
    change (∑ w : Fin 4, (A 2 w : ℤ)) - A 2 2 = _
    rw [Fin.sum_univ_four]; ring
  have l12 : reducedLaplacian A 1 2 = - A 2 3 := by
    change (0 : ℤ) - A 2 3 = _
    ring
  have l20 : reducedLaplacian A 2 0 = - A 3 1 := by
    change (0 : ℤ) - A 3 1 = _
    ring
  have l21 : reducedLaplacian A 2 1 = - A 3 2 := by
    change (0 : ℤ) - A 3 2 = _
    ring
  have l22 : reducedLaplacian A 2 2 = A 3 0 + A 3 1 + A 3 2 := by
    change (∑ w : Fin 4, (A 3 w : ℤ)) - A 3 3 = _
    rw [Fin.sum_univ_four]; ring
  have hn : ∀ i j, 0 ≤ (A i j : ℤ) := fun i j => Int.natCast_nonneg _
  simp only [dA, dB, l00, l01, l02, l10, l11, l12, l20, l21, l22]
  clear l00 l01 l02 l10 l11 l12 l20 l21 l22 hb h
  have n00 := hn 0 0; generalize (A 0 0 : ℤ) = x00 at *
  have n01 := hn 0 1; generalize (A 0 1 : ℤ) = x01 at *
  have n02 := hn 0 2; generalize (A 0 2 : ℤ) = x02 at *
  have n03 := hn 0 3; generalize (A 0 3 : ℤ) = x03 at *
  have n10 := hn 1 0; generalize (A 1 0 : ℤ) = x10 at *
  have n11 := hn 1 1; generalize (A 1 1 : ℤ) = x11 at *
  have n12 := hn 1 2; generalize (A 1 2 : ℤ) = x12 at *
  have n13 := hn 1 3; generalize (A 1 3 : ℤ) = x13 at *
  have n20 := hn 2 0; generalize (A 2 0 : ℤ) = x20 at *
  have n21 := hn 2 1; generalize (A 2 1 : ℤ) = x21 at *
  have n22 := hn 2 2; generalize (A 2 2 : ℤ) = x22 at *
  have n23 := hn 2 3; generalize (A 2 3 : ℤ) = x23 at *
  have n30 := hn 3 0; generalize (A 3 0 : ℤ) = x30 at *
  have n31 := hn 3 1; generalize (A 3 1 : ℤ) = x31 at *
  have n32 := hn 3 2; generalize (A 3 2 : ℤ) = x32 at *
  have n33 := hn 3 3; generalize (A 3 3 : ℤ) = x33 at *
  constructor
  · have h0 : 0 ≤ x10*x20*x30 + x10*x20*x31 + x10*x20*x32 + x10*x21*x30 + x10*x21*x31 + x10*x21*x32 + x10*x23*x30 + x10*x23*x31 + x12*x20*x30 + x12*x20*x31 + x12*x20*x32 + x12*x23*x30 + x13*x20*x30 + x13*x20*x32 + x13*x21*x30 + x13*x23*x30 := by positivity
    refine h0.trans (le_of_eq ?_)
    ring
  · have h0 : 0 ≤ x01*x20*x31 + x01*x21*x30 + x01*x21*x31 + x01*x21*x32 + x01*x23*x31 + x02*x10*x32 + x02*x12*x30 + x02*x12*x31 + x02*x12*x32 + x02*x13*x32 + x03*x10*x23 + x03*x12*x23 + x03*x13*x20 + x03*x13*x21 + x03*x13*x23 + x10*x12*x32 + x10*x13*x23 + 2*x10*x20*x30 + x10*x20*x31 + x10*x20*x32 + x10*x21*x30 + x10*x21*x31 + x10*x23*x30 + x12*x20*x30 + x12*x20*x32 + x12*x30*x32 + x13*x20*x23 + x13*x20*x30 + x13*x23*x30 + x20*x21*x31 + x21*x30*x31 := by positivity
    rw [← sub_nonneg]
    refine h0.trans (le_of_eq ?_)
    linear_combination (-1 : ℤ) * (x20*x31 + x21*x30 + x21*x31 + x21*x32 + x23*x31) * b1 - (x10*x32 + x12*x30 + x12*x31 + x12*x32 + x13*x32) * b2 - (x10*x23 + x12*x23 + x13*x20 + x13*x21 + x13*x23) * b3

end EulerAlex

namespace EulerAlex
open Polynomial OMA.S_arxiv_2401_14927_c2

lemma finish3 (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) (P : ℤ[X])
    (hP : P = C a + C b * X + C b * X ^ 2 + C a * X ^ 3) :
    (∀ k, 0 ≤ P.coeff k) ∧ (∀ k, P.coeff k * P.coeff (k + 2) ≤ P.coeff (k + 1) ^ 2) ∧
      (∀ i j k, i < j → j < k → P.coeff i ≠ 0 → P.coeff k ≠ 0 → P.coeff j ≠ 0) ∧
      (∀ k, 2 * (k + 1) ≤ 4 → P.coeff k ≤ P.coeff (k + 1)) := by
  have c0 : P.coeff 0 = a := by subst hP; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]; simp
  have c1 : P.coeff 1 = b := by subst hP; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]; simp
  have c2 : P.coeff 2 = b := by subst hP; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]; simp
  have c3 : P.coeff 3 = a := by subst hP; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]; simp
  have c4 : ∀ k, P.coeff (k + 4) = 0 := by intro k; subst hP; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]; simp
  have c4' : ∀ k, 4 ≤ k → P.coeff k = 0 := by
    intro k hk; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [add_comm]; exact c4 j
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    rcases k with _ | _ | _ | _ | k <;> (try simp only [Nat.zero_add, Nat.reduceAdd, c0, c1, c2, c3]) <;>
      first | omega | exact (c4 k).ge
  · intro k
    rcases k with _ | _ | k
    · simp only [Nat.zero_add, c0, c1, c2]; nlinarith
    · simp only [Nat.zero_add, Nat.reduceAdd, c1, c2, c3]; nlinarith
    · rw [c4 k]; nlinarith [sq_nonneg (P.coeff (k + 2 + 1))]
  · intro i j k hij hjk hi hk
    have hk4 : k < 4 := by by_contra h; exact hk (c4' k (by omega))
    have hi' : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h; push Not at h; obtain ⟨h1, h2⟩ := h
      interval_cases k <;> simp_all
    have hb : b ≠ 0 := by omega
    have : j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl <;> simp only [c1, c2] <;> exact hb
  · intro k hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> (try simp only [Nat.zero_add, Nat.reduceAdd, c0, c1, c2]) <;> omega

lemma finish2 (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) (P : ℤ[X])
    (hP : P = C a + C b * X + C a * X ^ 2) :
    (∀ k, 0 ≤ P.coeff k) ∧ (∀ k, P.coeff k * P.coeff (k + 2) ≤ P.coeff (k + 1) ^ 2) ∧
      (∀ i j k, i < j → j < k → P.coeff i ≠ 0 → P.coeff k ≠ 0 → P.coeff j ≠ 0) ∧
      (∀ k, 2 * (k + 1) ≤ 3 → P.coeff k ≤ P.coeff (k + 1)) := by
  have c0 : P.coeff 0 = a := by subst hP; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]; simp
  have c1 : P.coeff 1 = b := by subst hP; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]; simp
  have c2 : P.coeff 2 = a := by subst hP; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]; simp
  have c3 : ∀ k, P.coeff (k + 3) = 0 := by intro k; subst hP; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]; simp
  have c3' : ∀ k, 3 ≤ k → P.coeff k = 0 := by
    intro k hk; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [add_comm]; exact c3 j
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    rcases k with _ | _ | _ | k <;> (try simp only [Nat.zero_add, Nat.reduceAdd, c0, c1, c2]) <;>
      first | omega | exact (c3 k).ge
  · intro k
    rcases k with _ | k
    · simp only [Nat.zero_add, c0, c1, c2]; nlinarith
    · rw [c3 k]; nlinarith [sq_nonneg (P.coeff (k + 1 + 1))]
  · intro i j k hij hjk hi hk
    have hk4 : k < 3 := by by_contra h; exact hk (c3' k (by omega))
    have hk2 : k = 2 := by omega
    have hj : j = 1 := by omega
    subst hk2; subst hj
    rw [c2] at hk; rw [c1]; omega
  · intro k hk
    have : k = 0 := by omega
    subst this; simp only [Nat.zero_add, c0, c1]; omega

lemma finish1 (a : ℤ) (ha : 0 ≤ a) (P : ℤ[X]) (hP : P = C a + C a * X) :
    (∀ k, 0 ≤ P.coeff k) ∧ (∀ k, P.coeff k * P.coeff (k + 2) ≤ P.coeff (k + 1) ^ 2) ∧
      (∀ i j k, i < j → j < k → P.coeff i ≠ 0 → P.coeff k ≠ 0 → P.coeff j ≠ 0) ∧
      (∀ k, 2 * (k + 1) ≤ 2 → P.coeff k ≤ P.coeff (k + 1)) := by
  have c0 : P.coeff 0 = a := by subst hP; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]; simp
  have c1 : P.coeff 1 = a := by subst hP; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]; simp
  have c2 : ∀ k, P.coeff (k + 2) = 0 := by intro k; subst hP; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    rcases k with _ | _ | k <;> (try simp only [Nat.zero_add, c0, c1]) <;>
      first | omega | exact (c2 k).ge
  · intro k
    rw [c2 k, mul_zero]; positivity
  · intro i j k hij hjk hi hk
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
    rw [add_comm] at hk; exact absurd (c2 l) hk
  · intro k hk
    have : k = 0 := by omega
    subst this; simp only [Nat.zero_add, c0, c1]; omega

lemma ineqs2 (A : Fin 3 → Fin 3 → ℕ) (h : Eulerian A) :
    let L := reducedLaplacian A
    0 ≤ L 0 0 * L 1 1 - L 0 1 * L 1 0 ∧ L 0 0 * L 1 1 - L 0 1 * L 1 0 ≤
      2 * (L 0 0 * L 1 1) - L 0 1 * L 0 1 - L 1 0 * L 1 0 := by
  have hb : ∀ v, ∑ w, (A v w : ℤ) = ∑ w, (A w v : ℤ) := fun v => by exact_mod_cast h v
  have b1 := hb 1
  have b2 := hb 2
  simp only [Fin.sum_univ_three] at b1 b2
  have l00 : reducedLaplacian A 0 0 = A 1 0 + A 1 2 := by
    change (∑ w : Fin 3, (A 1 w : ℤ)) - A 1 1 = _
    rw [Fin.sum_univ_three]; ring
  have l01 : reducedLaplacian A 0 1 = - A 1 2 := by
    change (0 : ℤ) - A 1 2 = _
    ring
  have l10 : reducedLaplacian A 1 0 = - A 2 1 := by
    change (0 : ℤ) - A 2 1 = _
    ring
  have l11 : reducedLaplacian A 1 1 = A 2 0 + A 2 1 := by
    change (∑ w : Fin 3, (A 2 w : ℤ)) - A 2 2 = _
    rw [Fin.sum_univ_three]; ring
  have hn : ∀ i j, 0 ≤ (A i j : ℤ) := fun i j => Int.natCast_nonneg _
  simp only [l00, l01, l10, l11]
  clear l00 l01 l10 l11 hb h
  have n10 := hn 1 0
  have n12 := hn 1 2
  have n20 := hn 2 0
  have n21 := hn 2 1
  have n01 := hn 0 1
  have n02 := hn 0 2
  generalize (A 1 0 : ℤ) = p at *
  generalize (A 1 2 : ℤ) = q at *
  generalize (A 2 0 : ℤ) = r at *
  generalize (A 2 1 : ℤ) = s at *
  generalize (A 0 1 : ℤ) = u at *
  generalize (A 0 2 : ℤ) = v at *
  have h1 : p + q = u + s := by linarith
  have h2 : r + s = v + q := by linarith
  constructor
  · have : 0 ≤ p * r + p * s + q * r := by positivity
    nlinarith
  · have : 0 ≤ p * v + q * u := by positivity
    have hr : r = v + q - s := by linarith
    have hp : p = u + s - q := by linarith
    subst hr; subst hp
    nlinarith [mul_nonneg n01 n02, mul_nonneg n01 n12, mul_nonneg n21 n02]

end EulerAlex

open EulerAlex OMA.S_arxiv_2401_14927_c2 Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_14927_c2.main := by
  refine ⟨?_, ?_⟩
  · intro m hm A hA
    interval_cases m
    · have hP : alexanderPoly A = 1 := by simp [alexanderPoly]
      rw [hP]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k; rw [coeff_one]; split_ifs <;> norm_num
      · intro k; simp [coeff_one]
      · intro i j k hij hjk hi hk
        rw [coeff_one] at hk; simp [show k ≠ 0 by omega] at hk
      · intro k hk; omega
    · refine finish1 _ ?_ _ (poly1 (reducedLaplacian A))
      have : reducedLaplacian A 0 0 = A 1 0 := by
        simp [reducedLaplacian, Fin.sum_univ_two]
      rw [this]; positivity
    · obtain ⟨h1, h2⟩ := ineqs2 A hA
      exact finish2 _ _ h1 h2 _ (poly2 (reducedLaplacian A))
    · obtain ⟨h1, h2⟩ := ineqs3 A hA
      exact finish3 _ _ h1 h2 _ (poly3 (reducedLaplacian A))
  · intro m A k hk
    have h := palin (reducedLaplacian A)
    have h2 := congrArg (fun P => P.coeff k) h
    simp only [coeff_reflect, revAt_le hk] at h2
    exact h2.symm
