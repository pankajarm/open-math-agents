import OMAStatements.S_oeis_a000918_c2

-- Part (i): statement by @rabdelaal. First proof by @oh-meh (PR 20112).
-- The valuation argument follows @vavo's version (commit 8a1aaebd5c).
-- Copied from upstream main proofs/oeis-a000918.lean with the namespace renamed.
-- Parts (ii), (iii): completing edition by @pankajarm.
open Nat
open OMA.S_oeis_a000918_c2


private theorem val (m : ℕ) : (catalan m).factorization 2 + 1 = (digits 2 (m+1)).sum := by
  have eq : catalan m * (m+1).factorial * m.factorial = (2*m).factorial := by
    rw [factorial_succ, ← mul_assoc (catalan m), mul_comm (catalan m) (m+1),
      succ_mul_catalan_eq_centralBinom, centralBinom_eq_two_mul_choose]
    simpa [two_mul] using add_choose_mul_factorial_mul_factorial m m
  have nz : catalan m ≠ 0 := by
    intro h
    exact factorial_ne_zero _ (by simpa [h] using eq.symm)
  have v := congrArg (fun z : ℕ => z.factorization 2) eq
  simp [nz, factorial_ne_zero, factorization_factorial_mul prime_two] at v
  have h := sub_one_mul_factorization_factorial (n := m+1) prime_two
  have b := digit_sum_le 2 (m+1)
  simp only [Nat.reduceSub, one_mul] at h
  omega

-- An n-bit word has weight at most n, with equality precisely for all ones.
private lemma maxWeight (n m : ℕ) (h : m < 2^n) :
    (digits 2 m).sum ≤ n ∧ ((digits 2 m).sum = n ↔ m+1 = 2^n) := by
  induction n generalizing m with
  | zero => simp [show m = 0 by simpa using h]
  | succ n ih =>
    rw [pow_succ] at h ⊢
    rcases m with _ | m
    · simp only [digits_zero, List.sum_nil]; omega
    rw [digits_eq_cons_digits_div (by decide) (by omega), List.sum_cons]
    have := ih ((m+1)/2) (by omega)
    omega

private theorem partI : ∀ n > 0, (2 ^ n - 2) = sInf { m | (catalan m).factorization 2 = n - 1 } := by
  intro n hn
  have hp : 2 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  symm
  apply IsLeast.csInf_eq
  constructor
  · have := maxWeight n (2^n-2+1) (by omega)
    have := val (2^n-2)
    exact show (catalan (2^n-2)).factorization 2 = n-1 by omega
  · intro m hm
    change (catalan m).factorization 2 = n-1 at hm
    by_contra! h
    have := maxWeight n (m+1) (by omega)
    have := val m
    omega

private lemma lacks_zero : ¬ Lacks 0 := by
  simp [Lacks, decDigits]

private lemma lacks_mk (q d : ℕ) (hd : d < 10) :
    Lacks (10 * q + d) ↔ (8 ≤ d ∧ (q = 0 ∨ Lacks q)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [mul_zero, zero_add, true_or, and_true]
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · simp [Lacks, decDigits]
    · rw [Lacks, decDigits, if_neg (by omega), Nat.digits_of_lt 10 d (by omega) hd]
      simp
  · have h0 : 10 * q + d ≠ 0 := by omega
    have : Nat.digits 10 (10 * q + d) = d :: Nat.digits 10 q := by
      rw [Nat.digits_def' (by norm_num) (by omega)]
      congr 1
      · omega
      · congr 1; omega
    simp only [Lacks, decDigits, if_neg h0, this, List.mem_cons,
      forall_eq_or_imp, Finset.mem_range, not_lt, show q ≠ 0 by omega, false_or, if_false]

private lemma count_eq_sum (n : ℕ) : OMA.S_oeis_a000918_c2.count n = ∑ k ∈ Finset.range (10 ^ n), if Lacks k then 1 else 0 := by
  rw [OMA.S_oeis_a000918_c2.count, Finset.card_filter]


private lemma sum_blocks (M : ℕ) (g : ℕ → ℕ) :
    ∑ k ∈ Finset.range (10 * M), g k = ∑ q ∈ Finset.range M, ∑ d ∈ Finset.range 10, g (10 * q + d) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 10 * (M + 1) = 10 * M + 10 by ring, Finset.sum_range_add, ih, Finset.sum_range_succ _ M]

private theorem count_formula (n : ℕ) : OMA.S_oeis_a000918_c2.count n + 2 = 2 ^ (n + 1) := by
  induction n with
  | zero =>
    rw [count_eq_sum]; simp [lacks_zero]
  | succ n ih =>
    have key : ∀ q, (∑ d ∈ Finset.range 10, if Lacks (10 * q + d) then 1 else 0) =
        2 * ((if q = 0 then 1 else 0) + if Lacks q then 1 else 0) := by
      intro q
      rw [Finset.sum_congr rfl (fun d hd => by rw [if_congr (lacks_mk q d (Finset.mem_range.mp hd)) rfl rfl])]
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp [lacks_zero]; decide
      · by_cases h : Lacks q <;> simp [h, show q ≠ 0 by omega] <;> decide
    rw [count_eq_sum, pow_succ, mul_comm, sum_blocks, Finset.sum_congr rfl (fun q _ => key q),
      ← Finset.mul_sum, Finset.sum_add_distrib, ← count_eq_sum] at *
    have : (∑ q ∈ Finset.range (10 ^ n), if q = 0 then 1 else 0) = 1 := by
      rw [Finset.sum_ite_eq' (Finset.range (10 ^ n)) 0 (fun _ => 1)]
      simp [(pow_pos (by norm_num : (0:ℕ) < 10) n)]
    rw [this]; rw [pow_succ]; omega


theorem OMA.solution : type_of% @OMA.S_oeis_a000918_c2.main := by
  refine ⟨partI, fun n _ => ?_, fun n hn => ?_⟩
  · have := count_formula n
    have h2 : (OMA.S_oeis_a000918_c2.count n : ℤ) + 2 = 2 ^ (n + 1) := by exact_mod_cast this
    rw [a]; linarith
  · have := count_formula n
    rw [a]; intro h
    have h2 : (OMA.S_oeis_a000918_c2.count n : ℤ) + 2 = 2 ^ (n + 1) := by exact_mod_cast this
    rw [h, pow_succ] at h2
    have : (0:ℤ) < 2 ^ n := by positivity
    linarith
