import OMAStatements.S_oeis_a265946_c2
import Mathlib

namespace OMA.P265946c2

open OMA.S_oeis_a265946_c2

/-- The sum of the positive differences along the trajectory of n. -/
private noncomputable def upSum (n : ℕ) : ℤ := ∑ i ∈ Finset.range (stop n), max (diff n i) 0

/-- The negated sum of the negative differences along the trajectory of n. -/
private noncomputable def downSum (n : ℕ) : ℤ := -∑ i ∈ Finset.range (stop n), min (diff n i) 0

private lemma collatz_two_mul (n : ℕ) : collatz (2 * n) = n := by
  unfold collatz
  rw [if_pos (by omega)]
  omega

private lemma iter_succ_two_mul (t n : ℕ) : collatz^[t + 1] (2 * n) = collatz^[t] n := by
  rw [Function.iterate_succ_apply, collatz_two_mul]

private lemma reach_two_mul {n : ℕ} (h : ∃ t, collatz^[t] n = 1) :
    ∃ t, collatz^[t] (2 * n) = 1 := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t + 1, by rw [iter_succ_two_mul]; exact ht⟩

private lemma stop_mem {n : ℕ} (h : ∃ t, collatz^[t] n = 1) : collatz^[stop n] n = 1 :=
  Nat.sInf_mem h

private lemma stop_two_mul {n : ℕ} (hn : 1 ≤ n) (h : ∃ t, collatz^[t] n = 1) :
    stop (2 * n) = stop n + 1 := by
  have hmem : collatz^[stop n] n = 1 := stop_mem h
  have hup : stop (2 * n) ≤ stop n + 1 :=
    Nat.sInf_le (show collatz^[stop n + 1] (2 * n) = 1 by rw [iter_succ_two_mul]; exact hmem)
  have hmem2 : collatz^[stop (2 * n)] (2 * n) = 1 := stop_mem (reach_two_mul h)
  have hlow : stop n + 1 ≤ stop (2 * n) := by
    rcases Nat.eq_zero_or_pos (stop (2 * n)) with h0 | h0
    · rw [h0] at hmem2
      simp only [Function.iterate_zero_apply] at hmem2
      omega
    · obtain ⟨u, hu⟩ : ∃ u, stop (2 * n) = u + 1 := ⟨stop (2 * n) - 1, by omega⟩
      rw [hu, iter_succ_two_mul] at hmem2
      have hle : stop n ≤ u := Nat.sInf_le hmem2
      omega
  omega

private lemma diff_two_mul_zero (n : ℕ) : diff (2 * n) 0 = -(n : ℤ) := by
  unfold diff
  simp only [Nat.zero_add, Function.iterate_one, Function.iterate_zero_apply, collatz_two_mul]
  push_cast
  ring

private lemma diff_two_mul_succ (n i : ℕ) : diff (2 * n) (i + 1) = diff n i := by
  unfold diff
  rw [iter_succ_two_mul, iter_succ_two_mul]

private lemma upSum_two_mul {n : ℕ} (hn : 1 ≤ n) (h : ∃ t, collatz^[t] n = 1) :
    upSum (2 * n) = upSum n := by
  unfold upSum
  rw [stop_two_mul hn h, Finset.sum_range_succ']
  simp only [diff_two_mul_succ, diff_two_mul_zero]
  rw [max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg n)), add_zero]

private lemma downSum_two_mul {n : ℕ} (hn : 1 ≤ n) (h : ∃ t, collatz^[t] n = 1) :
    downSum (2 * n) = downSum n + (n : ℤ) := by
  unfold downSum
  rw [stop_two_mul hn h, Finset.sum_range_succ']
  simp only [diff_two_mul_succ, diff_two_mul_zero]
  rw [min_eq_left (neg_nonpos.mpr (Nat.cast_nonneg n))]
  ring

private lemma reach_mul_pow {n : ℕ} (h : ∃ t, collatz^[t] n = 1) (r : ℕ) :
    ∃ t, collatz^[t] (n * 2 ^ r) = 1 := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    have he : n * 2 ^ (r + 1) = 2 * (n * 2 ^ r) := by ring
    rw [he]
    exact reach_two_mul ih

private lemma upSum_mul_pow {n : ℕ} (hn : 1 ≤ n) (h : ∃ t, collatz^[t] n = 1) (r : ℕ) :
    upSum (n * 2 ^ r) = upSum n := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : 0 < 2 ^ r := by positivity
    have he : n * 2 ^ (r + 1) = 2 * (n * 2 ^ r) := by ring
    rw [he, upSum_two_mul (Nat.mul_pos hn hpow) (reach_mul_pow h r), ih]

private lemma downSum_mul_pow {n : ℕ} (hn : 1 ≤ n) (h : ∃ t, collatz^[t] n = 1) (r : ℕ) :
    downSum (n * 2 ^ r) = downSum n + (n : ℤ) * (2 ^ r - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : 0 < 2 ^ r := by positivity
    have he : n * 2 ^ (r + 1) = 2 * (n * 2 ^ r) := by ring
    rw [he, downSum_two_mul (Nat.mul_pos hn hpow) (reach_mul_pow h r), ih]
    push_cast
    ring

private lemma a_odd {k : ℕ} (hk : 1 ≤ k) : a (2 * k - 1) = upSum k := by
  unfold a upSum
  rw [if_pos (by omega), show (2 * k - 1 + 1) / 2 = k by omega]

private lemma a_even (k : ℕ) : a (2 * k) = downSum k := by
  unfold a downSum
  rw [if_neg (by omega), show 2 * k / 2 = k by omega]

private lemma stop_one : stop 1 = 0 :=
  Nat.le_zero.mp (Nat.sInf_le (show collatz^[0] 1 = 1 by simp))

private lemma upSum_one : upSum 1 = 0 := by
  unfold upSum
  rw [stop_one]
  simp

private lemma inv_odd (m r : ℕ) (hm : Odd m) (hm1 : 1 ≤ m)
    (h : ∃ t : ℕ, collatz^[t] ((m + 1) / 2) = 1) : a (m * 2 ^ r + 2 ^ r - 1) = a m := by
  obtain ⟨j, hj⟩ := hm
  have hpow : 0 < 2 ^ r := by positivity
  have hsum : m * 2 ^ r + 2 ^ r = 2 * ((j + 1) * 2 ^ r) := by subst hj; ring
  have he : m * 2 ^ r + 2 ^ r - 1 = 2 * ((j + 1) * 2 ^ r) - 1 := by omega
  have hm' : m = 2 * (j + 1) - 1 := by omega
  have hn : (m + 1) / 2 = j + 1 := by omega
  have h1 : a (2 * ((j + 1) * 2 ^ r) - 1) = upSum ((j + 1) * 2 ^ r) :=
    a_odd (Nat.mul_pos (by omega) hpow)
  have h2 : a m = upSum (j + 1) := by rw [hm', a_odd (by omega)]
  rw [hn] at h
  rw [he, h1, h2, upSum_mul_pow (by omega) h r]

private lemma pow_clause (k : ℕ) (hk : 1 ≤ k) : a (2 ^ k - 1) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hpow : 0 < 2 ^ j := by positivity
  have he : 2 ^ k - 1 = 2 * (1 * 2 ^ j) - 1 := by subst hj; ring_nf
  have hone : ∃ t : ℕ, collatz^[t] 1 = 1 := ⟨0, by simp⟩
  rw [he, a_odd (Nat.mul_pos (by omega) hpow), upSum_mul_pow (by omega) hone j, upSum_one]

private lemma grow (n r : ℕ) (hn : 1 ≤ n) (h : ∃ t : ℕ, collatz^[t] n = 1) :
    a (2 * (n * 2 ^ r)) = a (2 * n) + (n : ℤ) * (2 ^ r - 1) := by
  rw [a_even, a_even, downSum_mul_pow hn h r]

end OMA.P265946c2

theorem OMA.solution : type_of% @OMA.S_oeis_a265946_c2.main :=
  ⟨OMA.P265946c2.inv_odd, OMA.P265946c2.pow_clause, OMA.P265946c2.grow⟩
