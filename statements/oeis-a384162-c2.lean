-- corrects: oeis-a384162
import Mathlib

/-!
# Marked runs in words over an n-letter alphabet (OEIS A384162), with the Chebyshev argument corrected

A384162(n) counts words of length n over n letters with exactly one position
marked in each maximal constant run. A run of length r offers r choices.
The entry (John Tyler Rascoe, May 21 2025, offset 1, terms 1, 6, 45, 460, 5945, ...)
has the formula line: Conjecture: a(n) = n * A342168(n-1).
A342168(j) is U_j((j+3)/2), with U the Chebyshev polynomial of the second kind.

Sources: https://oeis.org/A384162 (offset 1), https://oeis.org/A342168 (offset 0).
Credit: corrected version by @pankajarm.

What changed. The former edition took the printed line literally, so its companion
value was U_j((j+3)/2) at j = n-1, that is U_{n-1}((n+2)/2). That fails at n = 2,
where it gives 2 * 4 = 8 while a(2) = 6. The entry's own generating function,
a(n) = [x^n] n*x/(1 - x*(1 - x + n)), gives n * U_{n-1}((n+1)/2), so the argument
of the printed companion is off by one half. This edition changes only that
argument: `companion j` is now U_j((j+2)/2), written with the integer argument
t = 2x = j + 2 in place of j + 3. The definitions of `words`, `markings`,
`markedWords` and `scaledU` are those of the former edition. The value
U_j((j+2)/2) is not claimed here to be a term of A342168. The same failure of the
printed line at n = 2 was noted earlier in umaia1234/agentic-conjectures, pull
request 2.
-/

namespace OMA.S_oeis_a384162_c2

def words (q : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range q).flatMap fun c => (words q k).map (c :: ·)

def markings (w : List ℕ) : ℕ := ((w.splitBy (· == ·)).map List.length).prod

def markedWords (n : ℕ) : ℕ := ((words n n).map markings).sum

/-- `U_j(t/2)` obtained from the Chebyshev recurrence. -/
def scaledU (t : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => t
  | j + 2 => t * scaledU t (j + 1) - scaledU t j

/-- `U_j((j+2)/2)`; the former edition had `U_j((j+3)/2)`. -/
def companion (j : ℕ) : ℤ := scaledU ((j : ℤ) + 2) j

theorem main : ∀ n : ℕ, 1 ≤ n → (markedWords n : ℤ) = (n : ℤ) * companion (n - 1) := by
  sorry

end OMA.S_oeis_a384162_c2
