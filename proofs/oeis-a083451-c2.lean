import OMAStatements.S_oeis_a083451_c2
import Mathlib

/-! Let `rep n k` be `n` written `k` times. Appending one more copy gives
`rep n (k + 1) = n + 10 ^ L * rep n k` with `L` the number of digits of `n`, and `n < 10 ^ L`, so
the digit list of `rep n k` is the block of `n` repeated `k` times, by Nat.digits_append_digits and
an induction on `k`; its length is `k * L` and `rep n k = n * (1 + 10 ^ L + ... + 10 ^ ((k-1) * L))`.
Taking `k = n` gives the count of Worpel comment, and `n ^ n < (10 ^ L) ^ n` gives his comparison
with the digit count of `n ^ n`. The parent conjunct is reproved from the same recursion, by the
induction `n ^ (k + 1) + n * k <= rep n (k + 1)` of the parent proof. -/

namespace OMA.P_oeis_a083451_c2

open OMA.S_oeis_a083451_c2

/-- The base-10 concatenation of `n` with itself `k` times. -/
def rep (n k : ℕ) : ℕ := Nat.ofDigits 10 (List.flatten (List.replicate k (Nat.digits 10 n)))

theorem rep_succ (n k : ℕ) :
    rep n (k + 1) = n + 10 ^ (Nat.digits 10 n).length * rep n k := by
  simp [rep, List.replicate_succ, Nat.ofDigits_append, Nat.ofDigits_digits]

theorem digits_rep (n : ℕ) : ∀ k : ℕ,
    Nat.digits 10 (rep n k) = List.flatten (List.replicate k (Nat.digits 10 n))
  | 0 => by simp [rep]
  | k + 1 => by
      rw [rep_succ, ← Nat.digits_append_digits (by norm_num), digits_rep n k,
        List.replicate_succ, List.flatten_cons]

theorem length_rep (n k : ℕ) :
    (Nat.digits 10 (rep n k)).length = k * (Nat.digits 10 n).length := by
  rw [digits_rep]
  simp [List.length_flatten, List.map_replicate]

theorem rep_closed (n : ℕ) : ∀ k : ℕ,
    rep n k = n * ∑ i ∈ Finset.range k, 10 ^ (i * (Nat.digits 10 n).length)
  | 0 => by simp [rep]
  | k + 1 => by
      rw [rep_succ, rep_closed n k, Finset.sum_range_succ', Nat.mul_add]
      simp only [Finset.mul_sum, Nat.zero_mul, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring

theorem rep_self (n : ℕ) : rep n n = concatRep n := rfl

/-- The parent conjunct, Murthy conjecture, reproved here. -/
theorem murthy (n : ℕ) (hn : 1 < n) : 0 < (concatRep n : ℤ) - (n : ℤ) ^ n := by
  have h : ∀ k, n ^ (k + 1) + n * k ≤ rep n (k + 1) := by
    intro k
    induction k with
    | zero => simp [rep, Nat.ofDigits_digits]
    | succ k ih =>
      rw [rep_succ]
      have t : n + 1 ≤ 10 ^ (Nat.digits 10 n).length :=
        Nat.lt_base_pow_length_digits (by norm_num)
      nlinarith [Nat.mul_le_mul t ih, pow_succ n (k + 1), Nat.zero_le (n * n * k),
        Nat.zero_le (n ^ (k + 1))]
  have hx := h (n - 1)
  rw [Nat.sub_add_cancel hn.le, rep_self] at hx
  have p := Nat.mul_pos (Nat.zero_lt_of_lt hn) (Nat.sub_pos_of_lt hn)
  exact sub_pos.2 (by exact_mod_cast (Nat.lt_add_of_pos_right p).trans_le hx)

/-- The digit count of Worpel comment. -/
theorem digit_count (n : ℕ) (hn : 1 ≤ n) :
    (Nat.digits 10 (concatRep n)).length = n * (Nat.log 10 n + 1) := by
  rw [← rep_self, length_rep, Nat.length_digits 10 n (by norm_num) (by omega)]

/-- The comparison of Worpel comment, which is an inequality and not a strict one. -/
theorem power_digits_le (n : ℕ) (hn : 1 ≤ n) :
    (Nat.digits 10 (n ^ n)).length ≤ (Nat.digits 10 (concatRep n)).length := by
  have hb : (1 : ℕ) < 10 := by norm_num
  have hlt : n < 10 ^ (Nat.digits 10 n).length := Nat.lt_base_pow_length_digits hb
  have hne : n ≠ 0 := by omega
  rw [digit_count n hn, ← Nat.length_digits 10 n hb hne, Nat.digits_length_le_iff hb, pow_mul']
  exact Nat.pow_lt_pow_left hlt hne

end OMA.P_oeis_a083451_c2

open OMA.S_oeis_a083451_c2 OMA.P_oeis_a083451_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a083451_c2.main :=
  ⟨murthy, fun n _ => digits_rep n n, digit_count, power_digits_le, fun n hn => by
    rw [← rep_self, rep_closed, Nat.length_digits 10 n (by norm_num) (by omega)]⟩
