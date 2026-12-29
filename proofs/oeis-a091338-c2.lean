import OMAStatements.S_oeis_a091338_c2
import Mathlib

namespace OMA.P_oeis_a091338_c2
open OMA.S_oeis_a091338_c2

lemma k2 : kron2 3 = -1 := by decide

/-- `a(2m) = -a(m)` for `m ≥ 1`. -/
lemma a_even (m : ℕ) (hm : 1 ≤ m) : a (2 * m) = -a m := by
  unfold a
  obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
  rw [hk, kronecker, if_pos (by omega), k2, ← hk, Nat.mul_div_cancel_left _ (by norm_num)]
  ring

/-- For odd `n`, `a(n)` is the Jacobi symbol, which depends only on `n mod 12`. -/
lemma a_odd (n : ℕ) (hn : n % 2 = 1) : a n = jacobiSym 3 (n % 12) := by
  unfold a
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [kronecker, if_neg (by omega)]
  have := jacobiSym.mod_right 3 (Nat.odd_iff.mpr hn)
  simpa using this

lemma j1 : jacobiSym 3 1 = 1 := by norm_num
lemma j3 : jacobiSym 3 3 = 0 := by norm_num
lemma j5 : jacobiSym 3 5 = -1 := by norm_num
lemma j7 : jacobiSym 3 7 = -1 := by norm_num
lemma j9 : jacobiSym 3 9 = 0 := by norm_num
lemma j11 : jacobiSym 3 11 = 1 := by norm_num

lemma a_odd_val (n : ℕ) (hn : n % 2 = 1) :
    a n = if n % 12 = 1 ∨ n % 12 = 11 then 1 else if n % 12 = 5 ∨ n % 12 = 7 then -1 else 0 := by
  rw [a_odd n hn]
  have h : n % 12 = 1 ∨ n % 12 = 3 ∨ n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 9 ∨ n % 12 = 11 := by omega
  rcases h with h | h | h | h | h | h <;> rw [h] <;> simp [j3, j5, j7, j9, j11]

lemma c1 : ∀ n : ℕ, 1 ≤ n → (a n = 0 ↔ n % 3 = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      rw [a_even m (by omega), neg_eq_zero, ih m (by omega) (by omega)]
      omega
    · rw [a_odd_val n h]
      have h' : n % 12 = 1 ∨ n % 12 = 3 ∨ n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 9 ∨ n % 12 = 11 := by
        omega
      rcases h' with h' | h' | h' | h' | h' | h' <;> simp [h'] <;> omega

lemma a_four (m : ℕ) (hm : 1 ≤ m) : a (4 * m) = a m := by
  rw [show 4 * m = 2 * (2 * m) by ring, a_even _ (by omega), a_even _ hm]; ring

lemma c2 : ∀ n : ℕ, 1 ≤ n →
    (n % 12 = 1 ∨ n % 12 = 11 ∨ n % 48 = 4 ∨ n % 48 = 44) → a n = 1 := by
  intro n hn h
  rcases h with h | h | h | h
  · rw [a_odd_val n (by omega), if_pos (Or.inl h)]
  · rw [a_odd_val n (by omega), if_pos (Or.inr h)]
  · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
    rw [a_four m (by omega), a_odd_val m (by omega), if_pos (by omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
    rw [a_four m (by omega), a_odd_val m (by omega), if_pos (by omega)]

lemma c3 : ∀ n : ℕ, 1 ≤ n →
    (n % 12 = 5 ∨ n % 12 = 7 ∨ n % 48 = 20 ∨ n % 48 = 28) → a n = -1 := by
  intro n hn h
  rcases h with h | h | h | h
  · rw [a_odd_val n (by omega), if_neg (by omega), if_pos (Or.inl h)]
  · rw [a_odd_val n (by omega), if_neg (by omega), if_pos (Or.inr h)]
  · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
    rw [a_four m (by omega), a_odd_val m (by omega), if_neg (by omega), if_pos (by omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
    rw [a_four m (by omega), a_odd_val m (by omega), if_neg (by omega), if_pos (by omega)]

lemma c4 : a 2 = -1 := by
  have := a_even 1 (by norm_num)
  rw [show 2 * 1 = 2 by norm_num] at this
  rw [this, a_odd_val 1 (by norm_num)]
  norm_num

lemma c5 : ∀ n : ℕ, a (12 * n + 10) = -a (12 * n + 2) := by
  intro n
  rw [show 12 * n + 10 = 2 * (6 * n + 5) by ring, show 12 * n + 2 = 2 * (6 * n + 1) by ring,
    a_even _ (by omega), a_even _ (by omega), a_odd_val _ (by omega), a_odd_val _ (by omega)]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]; norm_num

lemma c6 : ∀ n : ℕ, a (12 * n + 14) = a (12 * n + 10) := by
  intro n
  rw [show 12 * n + 14 = 2 * (6 * n + 7) by ring, show 12 * n + 10 = 2 * (6 * n + 5) by ring,
    a_even _ (by omega), a_even _ (by omega), a_odd_val _ (by omega), a_odd_val _ (by omega)]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
  · rw [if_pos (by omega), if_pos (by omega)]

lemma c7 : ∀ n : ℕ, a (24 * n + 8) = -a (12 * n + 4) := by
  intro n
  rw [show 24 * n + 8 = 2 * (12 * n + 4) by ring, a_even _ (by omega)]

lemma c8 : ∀ n : ℕ, a (24 * n + 16) = -a (12 * n + 8) := by
  intro n
  rw [show 24 * n + 16 = 2 * (12 * n + 8) by ring, a_even _ (by omega)]

end OMA.P_oeis_a091338_c2

open OMA.P_oeis_a091338_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a091338_c2.main :=
  ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
