import OMAStatements.S_oeis_a159021_c2
import Mathlib

namespace OMA.P_oeis_a159021_c2

open OMA.S_oeis_a159021_c2 Nat

/-- Part (i), the former edition's proof (by @schulzee, upstream proofs/oeis-a159021.lean):
from a(0) = 4*4 + 3 on, a n = m*m + r with r <= 2m, and with N = 7*2^k either r + m = N, r <= m,
or r = N > m. So sqrt (a n) = m, and a square term has r = 0, m = N. -/
theorem part_one : ∀ n : ℕ, IsSquare (a n) → ∃ k : ℕ, a n = (7 * 2 ^ k) ^ 2 := fun n ⟨t, q⟩ => by
  obtain ⟨k, m, r, e, s, _⟩ : ∃ k m r, a n = m*m + r ∧ r ≤ m+m ∧
      (r + m = 7*2^k ∧ r ≤ m ∨ r = 7*2^k ∧ m < r) :=
    n.rec ⟨0, 4, 3, by decide⟩ fun _ ⟨k, m, r, e, s, o⟩ => by
      rw [a, e, sqrt_add_eq _ s]
      cases o
      · exact if h : m < 7*2^k then ⟨k, m, r+m, by omega⟩ else ⟨k+1, m, m, by rw [pow_succ]; omega⟩
      · exact ⟨k, m+1, r-m-1, by ring_nf; omega⟩
  obtain rfl : t = m := by rw [← sqrt_eq t, ← q, e, sqrt_add_eq _ s]
  exact ⟨k, by rw [q, sq]; congr 1 <;> omega⟩

/-- Two steps from m*m + N (with m < N <= 2m) reach (m+1)*(m+1) + (N - (m+1)). -/
theorem two_steps (n m N : ℕ) (h1 : m < N) (h2 : N ≤ 2 * m)
    (h : a n = m * m + (N - m)) : a (n + 2) = (m + 1) * (m + 1) + (N - (m + 1)) := by
  have e1 : a (n + 1) = m * m + N := by
    rw [a, h, sqrt_add_eq _ (by omega)]
    omega
  have e2 : a (n + 2) = m * m + N + m := by
    rw [a, e1, sqrt_add_eq _ (by omega)]
  rw [e2]
  ring_nf
  omega

/-- From m*m + (N - m) with m <= N <= 2m, the term N*N is reached after 2(N - m) steps. -/
theorem reach (N : ℕ) : ∀ d n m : ℕ, d = N - m → m ≤ N → N ≤ 2 * m →
    a n = m * m + (N - m) → a (n + 2 * d) = N * N := by
  intro d
  induction d with
  | zero =>
    intro n m hd h1 _ h
    have hm : m = N := by omega
    subst hm
    simpa using h
  | succ d ih =>
    intro n m hd h1 h2 h
    have h3 := two_steps n m N (by omega) h2 h
    have := ih (n + 2) (m + 1) (by omega) (by omega) (by omega) h3
    rw [show n + 2 * (d + 1) = n + 2 + 2 * d by ring]
    exact this

/-- One step from N*N (N >= 1) gives N*N + (2N - N); then 2N more steps reach (2N)^2. -/
theorem next_square (n N : ℕ) (h : a n = N * N) :
    a (n + 1 + 2 * N) = (2 * N) * (2 * N) := by
  have e1 : a (n + 1) = N * N + (2 * N - N) := by
    rw [a, h, sqrt_eq]
    omega
  exact reach (2 * N) N (n + 1) N (by omega) (by omega) (by omega) e1

theorem a_six : a 6 = 7 * 7 :=
  reach 7 3 0 4 rfl (by omega) (by omega) rfl

theorem part_two : ∀ k : ℕ, a (14 * 2 ^ k + k - 8) = (7 * 2 ^ k) ^ 2 := by
  intro k
  induction k with
  | zero => simpa [sq] using a_six
  | succ k ih =>
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h := next_square (14 * 2 ^ k + k - 8) (7 * 2 ^ k) (by rw [ih, sq])
    have hi : 14 * 2 ^ k + k - 8 + 1 + 2 * (7 * 2 ^ k) = 14 * 2 ^ (k + 1) + (k + 1) - 8 := by
      rw [pow_succ]
      omega
    rw [hi] at h
    rw [h, sq, pow_succ]
    ring

theorem part_three : {n : ℕ | IsSquare (a n)}.Infinite := by
  have hmono : StrictMono (fun k : ℕ => 14 * 2 ^ k + k - 8) := by
    apply strictMono_nat_of_lt_succ
    intro k
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    omega
  refine Set.infinite_of_injective_forall_mem hmono.injective ?_
  intro k
  show IsSquare (a (14 * 2 ^ k + k - 8))
  rw [part_two k]
  exact ⟨7 * 2 ^ k, sq _⟩

end OMA.P_oeis_a159021_c2

open OMA.P_oeis_a159021_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a159021_c2.main :=
  ⟨part_one, part_two, part_three⟩
