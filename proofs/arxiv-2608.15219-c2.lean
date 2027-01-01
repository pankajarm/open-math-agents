import OMAStatements.S_arxiv_2608_15219_c2
import Mathlib

namespace C2Proof_2608_15219

open OMA.S_arxiv_2608_15219_c2

variable {q : ℂ}

lemma qPoch_ne_zero (hq : ‖q‖ < 1) (n : ℕ) : qPoch q n ≠ 0 := by
  unfold qPoch
  rw [Finset.prod_ne_zero_iff]
  intro j _ h
  have h1 : q ^ (j + 1) = 1 := by linear_combination -h
  have : ‖q ^ (j + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  rw [h1, norm_one] at this; exact lt_irrefl _ this

lemma qPoch_succ (n : ℕ) : qPoch q (n + 1) = qPoch q n * (1 - q ^ (n + 1)) := by
  unfold qPoch; rw [Finset.prod_range_succ]

lemma qbinom_zero_right (hq : ‖q‖ < 1) (N : ℕ) : qbinom q N 0 = 1 := by
  unfold qbinom
  rw [if_pos (Nat.zero_le _), Nat.sub_zero]
  have : qPoch q 0 = 1 := by simp [qPoch]
  rw [this, one_mul, div_self (qPoch_ne_zero hq N)]

lemma qbinom_self (hq : ‖q‖ < 1) (N : ℕ) : qbinom q N N = 1 := by
  unfold qbinom
  rw [if_pos le_rfl, Nat.sub_self]
  have : qPoch q 0 = 1 := by simp [qPoch]
  rw [this, mul_one, div_self (qPoch_ne_zero hq N)]

lemma qbinom_of_lt {N k : ℕ} (h : N < k) : qbinom q N k = 0 := by
  unfold qbinom; rw [if_neg (by omega)]

/-- q-Pascal: `[N+1, k+1] = q^(N-k) [N, k] + [N, k+1]`. -/
lemma qpascal (hq : ‖q‖ < 1) (N k : ℕ) :
    qbinom q (N + 1) (k + 1) = q ^ (N - k) * qbinom q N k + qbinom q N (k + 1) := by
  rcases lt_trichotomy k N with h | h | h
  · obtain ⟨e, rfl⟩ : ∃ e, N = k + 1 + e := ⟨N - (k + 1), by omega⟩
    unfold qbinom
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    have e1 : k + 1 + e + 1 - (k + 1) = e + 1 := by omega
    have e2 : k + 1 + e - k = e + 1 := by omega
    have e3 : k + 1 + e - (k + 1) = e := by omega
    rw [e1, e2, e3, qPoch_succ (k + 1 + e), qPoch_succ e, qPoch_succ k]
    have h1 := qPoch_ne_zero hq (k + 1 + e)
    have h2 := qPoch_ne_zero hq e
    have h3 := qPoch_ne_zero hq k
    have h4 : (1 - q ^ (e + 1)) ≠ 0 := by
      have := qPoch_ne_zero hq (e + 1); rw [qPoch_succ] at this
      exact right_ne_zero_of_mul this
    have h5 : (1 - q ^ (k + 1)) ≠ 0 := by
      have := qPoch_ne_zero hq (k + 1); rw [qPoch_succ] at this
      exact right_ne_zero_of_mul this
    field_simp
    ring
  · subst h
    rw [qbinom_self hq, qbinom_self hq, qbinom_of_lt (by omega), Nat.sub_self]; ring
  · rw [qbinom_of_lt (by omega), qbinom_of_lt h, qbinom_of_lt (by omega)]; ring

/-- q-Vandermonde with block ordering `(A, j), (B, m - j)`. -/
lemma qvandermonde (hq : ‖q‖ < 1) (A B : ℕ) : ∀ m : ℕ,
    ∑ j ∈ Finset.range (m + 1), q ^ ((A - j) * (m - j)) * qbinom q A j * qbinom q B (m - j) =
      qbinom q (A + B) m := by
  induction B with
  | zero =>
    intro m
    rw [Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp [qbinom_zero_right hq]
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [qbinom_of_lt (N := 0) (k := m - j) (by omega)]; ring
  | succ B ih =>
    intro m
    rcases m with _ | k
    · simp [qbinom_zero_right hq]
    · rw [Finset.sum_range_succ, Nat.sub_self, qbinom_zero_right hq, mul_one,
        show A + (B + 1) = (A + B) + 1 by ring, qpascal hq (A + B) k, ← ih (k + 1), ← ih k,
        Finset.sum_range_succ (fun j => q ^ ((A - j) * (k + 1 - j)) * qbinom q A j *
          qbinom q B (k + 1 - j)), Nat.sub_self, qbinom_zero_right hq, mul_one,
        Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have e : k + 1 - j = (k - j) + 1 := by omega
      rw [e, qpascal hq B (k - j)]
      by_cases hA : j ≤ A
      · by_cases hB : k - j ≤ B
        · have : (A - j) * (k - j + 1) + (B - (k - j)) = (A + B - k) + (A - j) * (k - j) := by
            obtain ⟨a, rfl⟩ : ∃ a, A = j + a := ⟨A - j, by omega⟩
            obtain ⟨b, rfl⟩ : ∃ b, B = (k - j) + b := ⟨B - (k - j), by omega⟩
            have : j + a + (k - j + b) - k = a + b := by omega
            rw [this]
            have h1 : j + a - j = a := by omega
            have h2 : k - j + b - (k - j) = b := by omega
            rw [h1, h2]; ring
          calc q ^ ((A - j) * (k - j + 1)) * qbinom q A j *
                (q ^ (B - (k - j)) * qbinom q B (k - j) + qbinom q B (k - j + 1))
              = q ^ ((A - j) * (k - j + 1) + (B - (k - j))) * qbinom q A j * qbinom q B (k - j) +
                q ^ ((A - j) * (k - j + 1)) * qbinom q A j * qbinom q B (k - j + 1) := by
                rw [pow_add]; ring
            _ = _ := by rw [this, pow_add]; ring
        · rw [qbinom_of_lt (show B < k - j by omega), qbinom_of_lt (show B < k - j + 1 by omega)]
          ring
      · rw [qbinom_of_lt (show A < j by omega)]; ring

lemma zpow_add_nonneg (q : ℂ) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    q ^ (a + b) = q ^ a * q ^ b := by
  apply zpow_add'
  by_cases h : a + b = 0
  · right; right; omega
  · right; left; exact h

end C2Proof_2608_15219

open C2Proof_2608_15219 OMA.S_arxiv_2608_15219_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15219_c2.main := by
  intro q hq r1 r2 _
  set F : ℕ → ℕ → ℂ := fun n1 n2 =>
    q ^ ((n1 : ℤ) ^ 2 + (n2 : ℤ) ^ 2 + (r2 : ℤ) ^ 2 + (r1 : ℤ) ^ 2 + n1 * n2 + n2 * r2
          - n1 * r1 - n2 * r1) * qbinom q r2 n1 * qbinom q r1 n2 with hF
  have step1 : ∀ n1, ∑ n2 ∈ Finset.range (r1 + 1), F n1 n2 =
      ∑ m ∈ Finset.Ico n1 (n1 + (r1 + 1)), F n1 (m - n1) := by
    intro n1
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
  have step2 : ∑ n1 ∈ Finset.range (r2 + 1), ∑ m ∈ Finset.Ico n1 (n1 + (r1 + 1)), F n1 (m - n1) =
      ∑ m ∈ Finset.range (r1 + r2 + 1),
        ∑ n1 ∈ (Finset.range (m + 1)).filter (fun n1 => n1 ≤ r2 ∧ m - n1 ≤ r1), F n1 (m - n1) := by
    apply Finset.sum_comm'
    intro n1 m
    simp only [Finset.mem_range, Finset.mem_Ico, Finset.mem_filter]
    omega
  have step3 : ∀ m, ∑ n1 ∈ (Finset.range (m + 1)).filter (fun n1 => n1 ≤ r2 ∧ m - n1 ≤ r1),
      F n1 (m - n1) = ∑ n1 ∈ Finset.range (m + 1), F n1 (m - n1) := by
    intro m
    apply Finset.sum_filter_of_ne
    intro n1 _ hne
    by_contra hc
    apply hne
    simp only [hF]
    rcases not_and_or.1 hc with h | h
    · rw [qbinom_of_lt (N := r2) (k := n1) (by omega)]; ring
    · rw [qbinom_of_lt (N := r1) (k := m - n1) (by omega)]; ring
  have step4 : ∀ m, ∑ n1 ∈ Finset.range (m + 1), F n1 (m - n1) =
      q ^ ((r1 : ℤ) ^ 2 - r1 * m + (m : ℤ) ^ 2 + (r2 : ℤ) ^ 2) * qbinom q (r1 + r2) m := by
    intro m
    rw [add_comm r1 r2, ← qvandermonde hq r2 r1 m, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hA : j ≤ r2
    · simp only [hF]
      have hW : (0 : ℤ) ≤ (r1 : ℤ) ^ 2 - r1 * m + (m : ℤ) ^ 2 + (r2 : ℤ) ^ 2 := by
        nlinarith [sq_nonneg ((r1 : ℤ) - m), sq_nonneg (r2 : ℤ), sq_nonneg (m : ℤ),
          sq_nonneg (r1 : ℤ)]
      have hexp : (j : ℤ) ^ 2 + ((m - j : ℕ) : ℤ) ^ 2 + (r2 : ℤ) ^ 2 + (r1 : ℤ) ^ 2 +
          j * ((m - j : ℕ) : ℤ) + ((m - j : ℕ) : ℤ) * r2 - j * r1 - ((m - j : ℕ) : ℤ) * r1 =
          ((r1 : ℤ) ^ 2 - r1 * m + (m : ℤ) ^ 2 + (r2 : ℤ) ^ 2) + (((r2 - j) * (m - j) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hA, Nat.cast_sub (show j ≤ m by omega)]
        ring
      rw [hexp, zpow_add_nonneg q hW (by positivity), zpow_natCast]
      ring
    · simp only [hF]
      rw [qbinom_of_lt (N := r2) (k := j) (by omega)]; ring
  show ∑ n1 ∈ Finset.range (r2 + 1), ∑ n2 ∈ Finset.range (r1 + 1), F n1 n2 = _
  simp only [step1]
  rw [step2]
  apply Finset.sum_congr rfl
  intro m _
  rw [step3, step4]
