import OMAStatements.S_oeis_a190036_c2
import Mathlib

/-!
Proof outline. `extend m row` only looks at the first three entries of `row`. For every
nonincreasing triple a ≥ b ≥ c in 0..4 the number of completions with m + 4 more entries is given
in closed form (`F`): constant or linear in m, except for the triples starting with 1, where it
is the sum `q` of an arithmetic progression. `G` is the same count written as a function of the
three latest entries (`extG`), and `cfG` proves the closed form by induction on m, each step being
the defining sum over the allowed next entries. Unrolling the first three entries
gives a(m + 5) = m^2 + 13 m + 39 (`seq_cf`), that is a(n) = n^2 + 3 n - 1 for n ≥ 5; the values
a(1), ..., a(4) are computed. The recurrence for n > 6 and the coefficient identities follow.
-/

namespace OMA.P_oeis_a190036_c2
open OMA.S_oeis_a190036_c2

lemma ext_succ (m : ℕ) (row : List ℕ) : extend (m + 1) row =
    (Finset.range 5).sum fun x =>
      if row.headD 0 ≤ x ∧ fits x row = true then extend m (x :: row) else 0 := by
  rw [extend]

/-- q m = 2 + 4 + 5 + ... + (m + 3). -/
def q : ℕ → ℤ
  | 0 => 2
  | m + 1 => q m + (m + 4)

lemma q2 (m : ℕ) : 2 * q m = (m : ℤ) ^ 2 + 7 * m + 4 := by
  induction m with
  | zero => simp [q]
  | succ m ih =>
    rw [q]
    push_cast
    linarith

/-- The number of completions by m + 4 more entries after the latest entries a, b, c. -/
def F (a b c m : ℕ) : ℤ :=
  match a, b, c with
  | 1, 0, 0 => q m
  | 1, 1, 0 => q (m + 1)
  | 1, 1, 1 => q (m + 1)
  | 2, 0, 0 => m + 3
  | 2, 1, 0 => m + 5
  | 2, 1, 1 => m + 5
  | 2, 2, 0 => m + 4
  | 2, 2, 1 => m + 5
  | 2, 2, 2 => m + 4
  | 3, 1, 0 => 2
  | 3, 1, 1 => 2
  | 3, 2, 1 => 1
  | 3, 2, 2 => 1
  | 3, 3, 1 => 1
  | 4, _, _ => 1
  | _, _, _ => 0

/-- The same count as `extend`, as a function of the three latest entries only. -/
def G : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, a, _, _ => if a = 4 then 1 else 0
  | m + 1, a, b, c => (Finset.range 5).sum fun x =>
      if a ≤ x ∧ (x = a ∨ x = b ∨ x = c ∨ x = a + b ∨ x = a + c ∨ x = b + c) then G m x a b else 0

lemma G_succ (m a b c : ℕ) : G (m + 1) a b c = (Finset.range 5).sum fun x =>
    if a ≤ x ∧ (x = a ∨ x = b ∨ x = c ∨ x = a + b ∨ x = a + c ∨ x = b + c) then G m x a b
    else 0 := by
  rw [G]

lemma extG : ∀ (m a b c : ℕ) (rest : List ℕ), extend m (a :: b :: c :: rest) = G m a b c := by
  intro m
  induction m with
  | zero =>
    intro a b c rest
    simp [extend, G]
  | succ m ih =>
    intro a b c rest
    rw [ext_succ, G_succ]
    apply Finset.sum_congr rfl
    intro x _
    rw [ih]
    simp [fits]

lemma cfG : ∀ (m a b c : ℕ), c ≤ b → b ≤ a → a ≤ 4 → G (m + 4) a b c = F a b c m := by
  intro m
  induction m with
  | zero =>
    intro a b c hcb hba ha
    interval_cases a <;> interval_cases b <;> interval_cases c <;> decide
  | succ m ih =>
    intro a b c hcb hba ha
    rw [show m + 1 + 4 = (m + 4) + 1 from rfl, G_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      simp [F, q, ih] <;> ring

lemma seq_eq (n : ℕ) (h : n ≠ 0) : OMA.S_oeis_a190036_c2.sequence n = extend (n + 2) [] := by
  unfold OMA.S_oeis_a190036_c2.sequence
  rw [if_neg h]

lemma seq_cf (m : ℕ) : OMA.S_oeis_a190036_c2.sequence (m + 5) = (m : ℤ) ^ 2 + 13 * m + 39 := by
  have h1 := q2 m
  have h2 := q2 (m + 1)
  rw [seq_eq _ (by omega), show m + 5 + 2 = (m + 4) + 1 + 1 + 1 from rfl]
  simp only [ext_succ (m + 4 + 1 + 1), ext_succ (m + 4 + 1), ext_succ (m + 4)]
  simp [Finset.sum_range_succ, fits, extG, cfG, F]
  push_cast at h2
  linarith

lemma s0 : OMA.S_oeis_a190036_c2.sequence 0 = 0 := by
  unfold OMA.S_oeis_a190036_c2.sequence
  rw [if_pos rfl]
lemma s1 : sequence 1 = 7 := by decide
lemma s2 : sequence 2 = 12 := by decide
lemma s3 : sequence 3 = 18 := by decide
lemma s4 : sequence 4 = 27 := by decide
lemma s5 : sequence 5 = 39 := by have h := seq_cf 0; simpa using h
lemma s6 : sequence 6 = 53 := by have h := seq_cf 1; norm_num at h; exact h

lemma recZ (k : ℕ) : sequence (k+7) = 3*sequence (k+6) - 3*sequence (k+5) + sequence (k+4) := by
  rcases k with _ | k
  · have h7 := seq_cf 2
    have h6 := seq_cf 1
    have h5 := seq_cf 0
    norm_num at h7 h6 h5
    rw [show 0 + 7 = 7 from rfl, show 0 + 6 = 6 from rfl, show 0 + 5 = 5 from rfl,
      show 0 + 4 = 4 from rfl, h7, h6, h5, s4]
    norm_num
  · have h8 := seq_cf (k + 3)
    have h7 := seq_cf (k + 2)
    have h6 := seq_cf (k + 1)
    have h5 := seq_cf k
    rw [show k + 1 + 7 = k + 3 + 5 from rfl, show k + 1 + 6 = k + 2 + 5 from rfl,
      show k + 1 + 5 = k + 1 + 5 from rfl, show k + 1 + 4 = k + 5 from rfl, h8, h7, h6, h5]
    push_cast
    ring

theorem main' :
    (∀ n : ℕ, lag 0 n - 3*lag 1 n + 3*lag 2 n - lag 3 n = numerator n) ∧
    (∀ k : ℕ, sequence (k+7) = 3*sequence (k+6) - 3*sequence (k+5) + sequence (k+4)) := by
  refine ⟨?_, recZ⟩
  intro n
  rcases Nat.lt_or_ge n 7 with hn | hn
  · interval_cases n <;> simp [lag, numerator, s0, s1, s2, s3, s4, s5, s6]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    have h := recZ k
    have e0 : lag 0 (k + 7) = sequence (k + 7) := by simp [lag]
    have e1 : lag 1 (k + 7) = sequence (k + 6) := by simp [lag]
    have e2 : lag 2 (k + 7) = sequence (k + 5) := by simp [lag]
    have e3 : lag 3 (k + 7) = sequence (k + 4) := by simp [lag]
    have e4 : numerator (k + 7) = 0 := by simp [numerator]
    rw [e0, e1, e2, e3, e4, h]
    ring

end OMA.P_oeis_a190036_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a190036_c2.main :=
  OMA.P_oeis_a190036_c2.main'
