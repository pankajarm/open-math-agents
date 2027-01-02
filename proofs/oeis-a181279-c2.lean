import OMAStatements.S_oeis_a181279_c2
import Mathlib

-- Edition of oeis-a181279. The namespace OMA.P181279c2 holds the merged parent proof
-- proofs/oeis-a181279.lean, with its declarations wrapped in that namespace and its final theorem
-- turned into parent_main; the lemmas after it add Kotesovec's closed form of the entry.

/-!
Proof. `cv n` tabulates `completions n` on the 82 states (`ce`), so the recurrence at k = 0 is a
kernel computation on tables (`B`). The step `advance` is linear and applies the same `step` to
every summand, so the recurrence at k + 1 follows from the one at k summand by summand (`R`).
The lag identity is `R` for n >= 10 and a table computation below. The closed form of Kotesovec
follows from the ten initial values, which the lag identity gives, and from `R`.
-/

open OMA.S_oeis_a181279_c2

namespace OMA.P181279c2

def cv : ℕ → List ℤ
  | 0 => (List.finRange 82).map finalCount
  | n + 1 => (List.finRange 82).map (advance fun t => (cv n).getD t 0)

theorem gd (f : State → ℤ) (s : State) : ((List.finRange 82).map f).getD s 0 = f s := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem ce : ∀ n (s : State), completions n s = (cv n).getD s 0
  | 0, s => (gd _ s).symm
  | n + 1, s => by rw [completions, funext (ce n), cv, gd]

set_option maxHeartbeats 400000000 in
theorem B : ∀ i < 82, (cv 10).getD i 0 = 14 * (cv 9).getD i 0 - 36 * (cv 8).getD i 0 -
    216 * (cv 7).getD i 0 + 1056 * (cv 6).getD i 0 - 384 * (cv 5).getD i 0 -
    3584 * (cv 4).getD i 0 + 4096 * (cv 3).getD i 0 := by
  decide +kernel

theorem R : ∀ k (s : State), completions (k + 10) s =
    14 * completions (k + 9) s - 36 * completions (k + 8) s - 216 * completions (k + 7) s +
      1056 * completions (k + 6) s - 384 * completions (k + 5) s - 3584 * completions (k + 4) s +
      4096 * completions (k + 3) s := by
  intro k
  induction k with
  | zero =>
    intro s
    simpa only [ce, zero_add] using B s s.2
  | succ k ih =>
    intro s
    change advance _ s = 14 * advance _ s - 36 * advance _ s - 216 * advance _ s +
      1056 * advance _ s - 384 * advance _ s - 3584 * advance _ s + 4096 * advance _ s
    simp only [advance, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold nextValue
    cases step s c
    · simp
    · exact ih _

set_option maxHeartbeats 400000000 in
/-- Barker's generating function and recurrence, the parent main, proved here and not assumed. -/
theorem parent_main :
    (∀ n : ℕ, lag 0 n - 14*lag 1 n + 36*lag 2 n + 216*lag 3 n - 1056*lag 4 n + 384*lag 5 n + 3584*lag 6 n - 4096*lag 7 n = numerator n) ∧
    (∀ k : ℕ, sequence (k+10) = 14*sequence (k+9) - 36*sequence (k+8) - 216*sequence (k+7) + 1056*sequence (k+6) - 384*sequence (k+5) - 3584*sequence (k+4) + 4096*sequence (k+3)) := by
  refine ⟨fun n => ?_, fun k => R k 0⟩
  rcases lt_or_ge n 10 with h | h
  · simp only [lag, OMA.S_oeis_a181279_c2.sequence, ce]
    interval_cases n <;> decide +kernel
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := R k 0
    simp [lag, numerator, OMA.S_oeis_a181279_c2.sequence]
    linarith

/-- Kotesovec's closed form, with the negative exponents written as divisions. -/
def F (n : ℕ) : ℚ :=
  3 * 2 ^ (3 * n) / 2 ^ 7 + (18 * (n : ℚ) - 105 - 17 * (-1 : ℚ) ^ n) * 4 ^ n / (3 * 4 ^ 4)
    - (6 * (n : ℚ) - 19 - 3 * (-1 : ℚ) ^ n) * 2 ^ n / (3 * 2 ^ 5)

/-- The closed form obeys the same seven-term recurrence, since 8, 4, 4, -4, 2, 2 and -2 are the
roots of its characteristic polynomial. -/
lemma Frec (k : ℕ) : F (k + 10) = 14 * F (k + 9) - 36 * F (k + 8) - 216 * F (k + 7) +
    1056 * F (k + 6) - 384 * F (k + 5) - 3584 * F (k + 4) + 4096 * F (k + 3) := by
  simp only [F]
  push_cast
  ring

/-- Kotesovec's closed form for every n from 3 on. -/
lemma closed : ∀ n : ℕ, 3 ≤ n → (sequence n : ℚ) = F n := by
  obtain ⟨h, hr⟩ := parent_main
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  have h9 := h 9
  simp [lag, numerator] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have key : ∀ k : ℕ, (sequence (k + 3) : ℚ) = F (k + 3) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k with
      | 0 => rw [show 0 + 3 = 3 from rfl, show sequence 3 = 9 from by omega]; norm_num [F]
      | 1 => rw [show 1 + 3 = 4 from rfl, show sequence 4 = 79 from by omega]; norm_num [F]
      | 2 => rw [show 2 + 3 = 5 from rfl, show sequence 5 = 766 from by omega]; norm_num [F]
      | 3 => rw [show 3 + 3 = 6 from rfl, show sequence 6 = 6060 from by omega]; norm_num [F]
      | 4 => rw [show 4 + 3 = 7 from rfl, show sequence 7 = 49928 from by omega]; norm_num [F]
      | 5 => rw [show 5 + 3 = 8 from rfl, show sequence 8 = 395024 from by omega]; norm_num [F]
      | 6 => rw [show 6 + 3 = 9 from rfl, show sequence 9 = 3170784 from by omega]; norm_num [F]
      | (i + 7) =>
        have a6 := ih (i + 6) (by omega)
        have a5 := ih (i + 5) (by omega)
        have a4 := ih (i + 4) (by omega)
        have a3 := ih (i + 3) (by omega)
        have a2 := ih (i + 2) (by omega)
        have a1 := ih (i + 1) (by omega)
        have a0 := ih i (by omega)
        simp only [show i + 6 + 3 = i + 9 by omega] at a6
        simp only [show i + 5 + 3 = i + 8 by omega] at a5
        simp only [show i + 4 + 3 = i + 7 by omega] at a4
        simp only [show i + 3 + 3 = i + 6 by omega] at a3
        simp only [show i + 2 + 3 = i + 5 by omega] at a2
        simp only [show i + 1 + 3 = i + 4 by omega] at a1
        have hrk := hr i
        have hF := Frec i
        rw [show i + 7 + 3 = i + 10 by omega]
        have hc : ((sequence (i + 10) : ℤ) : ℚ) = ((14*sequence (i+9) - 36*sequence (i+8)
          - 216*sequence (i+7) + 1056*sequence (i+6) - 384*sequence (i+5) - 3584*sequence (i+4)
          + 4096*sequence (i+3) : ℤ) : ℚ) := by
          exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) hrk
        push_cast at hc
        rw [hc, a6, a5, a4, a3, a2, a1, a0, hF]
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact key k

end OMA.P181279c2

open OMA.P181279c2 OMA.S_oeis_a181279_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a181279_c2.main :=
  ⟨parent_main.1, parent_main.2, closed⟩
