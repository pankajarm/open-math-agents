import OMAStatements.S_oeis_a006364_c2

-- Edition of oeis-a006364. The first conjunct is the parent main word for word; its proof is the
-- block argument of the merged parent proof proofs/oeis-a006364.lean, credited there to @yiklin21,
-- with the namespace renamed and the final theorem turned into parent_main. The rest of the file
-- proves the two membership comments of the entry (Aaron Weiner 2013, Amiram Eldar 2024).

namespace A006364c2Proof
open OMA.S_oeis_a006364_c2

instance : DecidablePred Qualifies := fun m => inferInstanceAs (Decidable (bitCount (m / 2) % 2 = 0))

lemma bitCount_bit (b r : ℕ) (hr : r < 2) :
    bitCount (2 * b + r) = bitCount b + r := by
  by_cases h : 2 * b + r = 0
  · have hb : b = 0 := by omega
    have hz : r = 0 := by omega
    simp [hb, hz]
  · unfold bitCount
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) h, List.sum_cons,
      show (2 * b + r) % 2 = r by omega, show (2 * b + r) / 2 = b by omega, Nat.add_comm]

/-- The first pair qualifies exactly when the binary weight of b is even. -/
lemma qualifies_iff (b i : ℕ) (hi : i < 4) :
    Qualifies (4 * b + i) ↔ i / 2 = bitCount b % 2 := by
  unfold Qualifies
  rw [show (4 * b + i) / 2 = 2 * b + i / 2 by omega, bitCount_bit b (i / 2) (by omega)]
  omega

lemma count_block (b i : ℕ) (hi : i ≤ 4) :
    Nat.count Qualifies (4 * b + i) =
      Nat.count Qualifies (4 * b) + min 2 (i - 2 * (bitCount b % 2)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.add_succ, Nat.count_succ, ih (by omega)]
    simp only [qualifies_iff b i (by omega)]
    split <;> omega

lemma count_blocks (b : ℕ) : Nat.count Qualifies (4 * b) = 2 * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, count_block b 4 (by decide), ih]
    omega

lemma nth_pair (b r : ℕ) (hr : r < 2) :
    Nat.nth Qualifies (2 * b + r) = 4 * b + (2 * (bitCount b % 2) + r) := by
  let i := 2 * (bitCount b % 2) + r
  have hi : i < 4 := by dsimp [i]; omega
  have hq : Qualifies (4 * b + i) := (qualifies_iff b i hi).2 (by dsimp [i]; omega)
  have hc := count_block b i (by omega)
  rw [count_blocks] at hc
  have hindex : Nat.count Qualifies (4 * b + i) = 2 * b + r := by dsimp [i] at hc ⊢; omega
  rw [← hindex]
  exact Nat.nth_count hq

/-- Yanev's formula: the parent main, proved here and not assumed. -/
lemma parent_main : ∀ n : ℕ, 1 ≤ n →
    (a n : ℤ) = 2 * (n : ℤ) + (-1 : ℤ) ^ (n - bitCount (n - 1)) - (3 + (-1 : ℤ) ^ n) / 2 := by
  intro n hn
  obtain ⟨b, r, hr, rfl⟩ : ∃ b r : ℕ, r < 2 ∧ n = 2 * b + r + 1 :=
    ⟨(n - 1) / 2, (n - 1) % 2, by omega, by omega⟩
  simp only [a, Nat.add_sub_cancel, nth_pair b r hr, bitCount_bit b r hr]
  simp only [neg_one_pow_eq_ite, Nat.even_iff]
  have h : bitCount b ≤ b := Nat.digit_sum_le 2 b
  split <;> split <;> omega

/-- Splitting off the last binary digit. -/
lemma bitCount_half (k : ℕ) : bitCount k = bitCount (k / 2) + k % 2 := by
  have h := bitCount_bit (k / 2) (k % 2) (Nat.mod_lt _ (by norm_num))
  rwa [show 2 * (k / 2) + k % 2 = k from by omega] at h

/-- Weiner's comment: k is a member exactly when k has an odd binary weight if and only if k is
odd. -/
lemma weiner (k : ℕ) : Qualifies k ↔ (Odd (bitCount k) ↔ Odd k) := by
  rw [Nat.odd_iff, Nat.odd_iff]
  have h := bitCount_half k
  have h2 : k % 2 < 2 := Nat.mod_lt _ (by norm_num)
  unfold Qualifies
  omega

/-- Legendre's theorem for the prime 2: the exponent of 2 in k factorial is k minus the binary
digit sum of k, the defining formula of A011371. -/
lemma legendre (k : ℕ) : padicValNat 2 (Nat.factorial k) = k - bitCount k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_factorial (p := 2) k
  simpa [bitCount] using h

/-- The trailing zeros of the binary representation of a positive number count its 2-adic
valuation. -/
lemma trailing : ∀ m : ℕ, m ≠ 0 → binTrailingZeros m = padicValNat 2 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hpos : 0 < m := Nat.pos_of_ne_zero hm
    rcases Nat.even_or_odd m with he | ho
    · have hmod : m % 2 = 0 := Nat.even_iff.1 he
      have hlt : m / 2 < m := Nat.div_lt_self hpos (by norm_num)
      have hne : m / 2 ≠ 0 := by omega
      have hih := ih (m / 2) hlt hne
      have hm2 : m = 2 * (m / 2) := by omega
      have hval : padicValNat 2 m = 1 + padicValNat 2 (m / 2) := by
        conv_lhs => rw [hm2]
        rw [padicValNat.mul (by norm_num) hne, padicValNat.self (by norm_num)]
      have key : binTrailingZeros m = binTrailingZeros (m / 2) + 1 := by
        rw [binTrailingZeros, binTrailingZeros,
          Nat.digits_def' (by norm_num : 1 < 2) hpos, hmod]
        simp
      rw [key, hih, hval]
      omega
    · have hmod : m % 2 = 1 := Nat.odd_iff.1 ho
      rw [binTrailingZeros, Nat.digits_def' (by norm_num : 1 < 2) hpos, hmod]
      simp [List.takeWhile, padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ m)]

/-- Eldar's comment: k is a member exactly when k factorial ends in an even number of binary
zeros. -/
lemma eldar (k : ℕ) : Qualifies k ↔ Even (binTrailingZeros (Nat.factorial k)) := by
  rw [trailing _ (Nat.factorial_ne_zero k), legendre, Nat.even_iff]
  have h := bitCount_half k
  have hle : bitCount k ≤ k := Nat.digit_sum_le 2 k
  unfold Qualifies
  omega

end A006364c2Proof

open A006364c2Proof OMA.S_oeis_a006364_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a006364_c2.main :=
  ⟨parent_main, weiner, legendre, fun k => trailing _ (Nat.factorial_ne_zero k), eldar⟩
