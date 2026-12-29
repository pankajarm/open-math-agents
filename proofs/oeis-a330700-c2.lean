import OMAStatements.S_oeis_a330700_c2
import Mathlib

namespace OMA.P_oeis_a330700_c2
open OMA.S_oeis_a330700_c2

/-- The matrix entry as a function of natural indices (0-based). -/
def m (i j : ℕ) : ℤ :=
  if i + 1 < 3 ∨ j + 1 < 3 then ((i : ℤ) + 1) * ((j : ℤ) + 1)
  else 2 * (((i : ℤ) + 1) + ((j : ℤ) + 1)) - 4

/-- The principal 2 x 2 minor on rows `i < j` (0 otherwise). -/
def term (i j : ℕ) : ℤ := if i < j then m i i * m j j - m i j * m j i else 0

def G (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, term i j

lemma e2_eq (n : ℕ) : e2 (M n) = G n := by
  unfold e2 G
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n, term i j) n]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range (fun j => term i j) n]
  apply Finset.sum_congr rfl
  intro j _
  simp [term, m, M]

lemma term_zero (n : ℕ) (hn : 2 ≤ n) : term 0 n = -((n : ℤ) - 1) ^ 2 := by
  unfold term m
  rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  push_cast; ring

lemma term_one (n : ℕ) (hn : 2 ≤ n) : term 1 n = -4 * ((n : ℤ) - 1) ^ 2 := by
  unfold term m
  rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  push_cast; ring

lemma term_ge (i n : ℕ) (hi : 2 ≤ i) (h : i < n) : term i n = -4 * ((n : ℤ) - i) ^ 2 := by
  unfold term m
  rw [if_pos h, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  ring

lemma term_not (i n : ℕ) (h : n ≤ i) : term i n = 0 := by
  unfold term; rw [if_neg (by omega)]

/-- Partial column sums. -/
lemma col_partial (n : ℕ) (hn : 2 ≤ n) : ∀ k : ℕ, k + 2 ≤ n →
    6 * ∑ i ∈ Finset.range (k + 2), term i n =
      -30 * ((n : ℤ) - 1) ^ 2 - 4 * (6 * (k : ℤ) * n ^ 2 - 6 * n * (((k : ℤ) + 2) ^ 2 - (k + 2) - 2)
        + ((k : ℤ) + 1) * (k + 2) * (2 * (k + 2) - 1) - 6) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Finset.sum_range_succ, Finset.sum_range_one, term_zero n hn, term_one n hn]
    push_cast; ring
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ, mul_add, ih (by omega), term_ge (k + 2) n (by omega) (by omega)]
    push_cast; ring

lemma G_succ (n : ℕ) : G (n + 1) = G n + ∑ i ∈ Finset.range n, term i n := by
  unfold G
  rw [Finset.sum_range_succ]
  have h1 : ∑ j ∈ Finset.range (n + 1), term n j = 0 :=
    Finset.sum_eq_zero (fun j hj => term_not n j (by simp at hj; omega))
  rw [h1, add_zero, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_range_succ]

lemma G_closed : ∀ k : ℕ, 6 * G (k + 2) = -((k : ℤ) * (k + 1) * (2 * ((k : ℤ) + 2) ^ 2 - 3)) := by
  intro k
  induction k with
  | zero =>
    simp [G, Finset.sum_range_succ, term, m]
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, G_succ, mul_add, ih]
    have h := col_partial (k + 2) (by omega) k (by omega)
    rw [h]
    push_cast; ring

theorem main' : ∀ n : ℕ, 1 < n → a (n - 1) = |e2 (M n)| := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [e2_eq, show k + 2 - 1 = k + 1 by omega]
  have h := G_closed k
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := by positivity
  have h3 : (0 : ℤ) ≤ 2 * ((k : ℤ) + 2) ^ 2 - 3 := by nlinarith
  have hnn : (0 : ℤ) ≤ (k : ℤ) * (k + 1) * (2 * ((k : ℤ) + 2) ^ 2 - 3) :=
    mul_nonneg (mul_nonneg hk0 (by linarith)) h3
  have hG : G (k + 2) ≤ 0 := by linarith
  rw [abs_of_nonpos hG]
  unfold a
  have e : (((k + 1 : ℕ) : ℤ) - 1) * ((k + 1 : ℕ) : ℤ) * (2 * ((k + 1 : ℕ) : ℤ) ^ 2 + 4 * ((k + 1 : ℕ) : ℤ) - 1)
      = 6 * (-G (k + 2)) := by
    push_cast; linarith
  rw [e, Int.mul_ediv_cancel_left _ (by norm_num)]
/-- Left factor of the rank 2 factorization `M n = FA n * FB n`. -/
def FA (n : ℕ) : Matrix (Fin n) (Fin 2) ℤ :=
  Matrix.of fun i c =>
    if c = 0 then (if i.val = 0 then 1 else 2) else (if i.val < 2 then 0 else (i.val : ℤ) - 1)

/-- Right factor of the rank 2 factorization. -/
def FB (n : ℕ) : Matrix (Fin 2) (Fin n) ℤ :=
  Matrix.of fun c j =>
    if c = 0 then (j.val : ℤ) + 1 else (if j.val = 0 then 1 else 2)

lemma M_fac (n : ℕ) : M n = FA n * FB n := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, M, FA, FB, Matrix.of_apply]
  simp only [if_true, Fin.isValue, one_ne_zero, if_false]
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  simp only
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp
  all_goals try rw [if_neg (by omega)]
  all_goals (push_cast; ring)

lemma charpoly_low : ∀ n k : ℕ, 1 < n → 2 < k → k ≤ n → (M n).charpoly.coeff (n - k) = 0 := by
  intro n k hn hk hkn
  rw [M_fac, Matrix.charpoly_mul_comm_of_le _ _ (by simp; omega)]
  simp only [Fintype.card_fin]
  rw [Polynomial.coeff_X_pow_mul', if_neg (by omega)]

end OMA.P_oeis_a330700_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a330700_c2.main :=
  ⟨OMA.P_oeis_a330700_c2.main', OMA.P_oeis_a330700_c2.charpoly_low⟩
