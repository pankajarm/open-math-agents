import OMAStatements.S_oeis_a284928_c2
import Mathlib

/-!
The two equivalences are bookkeeping on the pair p + q = 2k (q = 2k - p, and 4k - p = 2k + q, so the
second description is the first read at the other member of the pair). The membership of each k <= 14
is a finite check: the prime pair forces q = 2k - p, and p ranges over a bounded interval.
-/

namespace OMAproof284928

open OMA.S_oeis_a284928_c2

private lemma comment_iff (k : ℕ) :
    IsTerm k ↔ ∀ p : ℕ, p.Prime → p < 2*k → (2*k - p).Prime → ¬ (2*k + p).Prime := by
  constructor
  · intro hterm p hp hlt hq
    exact (hterm p (2*k - p) ⟨hp, hq, by omega⟩).2
  · intro h p q hpq
    obtain ⟨hp, hq, hsum⟩ := hpq
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    refine ⟨by omega, ?_⟩
    have hrw : 2*k - p = q := by omega
    exact h p hp (by omega) (by rw [hrw]; exact hq)

private lemma pari_iff (k : ℕ) :
    IsTerm k ↔ ∀ p q : ℕ, PairAt k p q → ¬ (2*k + p).Prime ∧ ¬ (4*k - p).Prime := by
  constructor
  · intro hterm p q hpq
    obtain ⟨hp, hq, hsum⟩ := hpq
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    refine ⟨(hterm p q ⟨hp, hq, hsum⟩).2, ?_⟩
    have hrw : 4*k - p = 2*k + q := by omega
    rw [hrw]
    exact (hterm q p ⟨hq, hp, by omega⟩).2
  · intro h p q hpq
    obtain ⟨hp, hq, hsum⟩ := hpq
    have hp2 := hp.two_le
    exact ⟨by omega, (h p q ⟨hp, hq, hsum⟩).1⟩

private lemma small_terms (k : ℕ) (hk : k ≤ 3) : IsTerm k := by
  intro p q hpq
  obtain ⟨hp, hq, hsum⟩ := hpq
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  refine ⟨by omega, ?_⟩
  obtain rfl : q = 2*k - p := by omega
  have hple : p ≤ 6 := by omega
  interval_cases k <;> interval_cases p <;> revert hp hq <;> decide

private lemma term_fourteen : IsTerm 14 := by
  intro p q hpq
  obtain ⟨hp, hq, hsum⟩ := hpq
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  refine ⟨by omega, ?_⟩
  obtain rfl : q = 28 - p := by omega
  have hple : p ≤ 26 := by omega
  interval_cases p <;> revert hp hq <;> decide

private lemma not_term (k : ℕ) (h4 : 4 ≤ k) (h13 : k ≤ 13) : ¬ IsTerm k := by
  intro hterm
  interval_cases k
  · exact (hterm 3 5 ⟨by norm_num, by norm_num, by norm_num⟩).2 (by norm_num)
  · exact (hterm 3 7 ⟨by norm_num, by norm_num, by norm_num⟩).2 (by norm_num)
  · exact (hterm 5 7 ⟨by norm_num, by norm_num, by norm_num⟩).2 (by norm_num)
  · exact (hterm 3 11 ⟨by norm_num, by norm_num, by norm_num⟩).2 (by norm_num)
  · exact (hterm 3 13 ⟨by norm_num, by norm_num, by norm_num⟩).2 (by norm_num)
  · exact (hterm 5 13 ⟨by norm_num, by norm_num, by norm_num⟩).2 (by norm_num)
  · exact (hterm 3 17 ⟨by norm_num, by norm_num, by norm_num⟩).2 (by norm_num)
  · exact (hterm 19 3 ⟨by norm_num, by norm_num, by norm_num⟩).2 (by norm_num)
  · exact (hterm 5 19 ⟨by norm_num, by norm_num, by norm_num⟩).2 (by norm_num)
  · exact (hterm 3 23 ⟨by norm_num, by norm_num, by norm_num⟩).2 (by norm_num)

end OMAproof284928

open OMAproof284928 OMA.S_oeis_a284928_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a284928_c2.main :=
  ⟨comment_iff, pari_iff,
    ⟨small_terms 0 (by norm_num), small_terms 1 (by norm_num), small_terms 2 (by norm_num),
      small_terms 3 (by norm_num), term_fourteen⟩,
    not_term⟩
