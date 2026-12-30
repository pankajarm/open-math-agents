-- corrects: oeis-a227784
import Mathlib

/-!
# A227784: Least number of fourth powers which add to -1 mod n.

Source: https://oeis.org/A227784
Credit: corrected version by @pankajarm (former edition by @laurilehtinen).

The entry. a(n) is the least number of fourth powers which add to -1 mod n (offset 1,
a(1) = 0). A comment in the entry reads: Conjecture: a(n) = 15 if n = 9 mod 16 and a(n) = 7
if n = 8 mod 16, otherwise a(n) <= 4. (The associated lower bounds are obvious.)

What is stated. The conjecture with the first residue corrected from 9 to 0, for every
n ≥ 1: a(n) = 15 if n ≡ 0 (mod 16), a(n) = 7 if n ≡ 8 (mod 16), and a(n) ≤ 4 otherwise.

Reading choices. The definition of a is the former edition's: the least k such that some k
residues x_1, ..., x_k mod n have x_1^4 + ... + x_k^4 = -1 in ZMod n. Zero terms are allowed
and the empty sum is 0, so a(1) = 0 as in the entry's data.

What changed. The former edition copied the printed residue 9 (mod 16). That is a misprint:
the entry's data has a(9) = 2 and a(16) = a(32) = 15, and the remark about obvious lower
bounds only makes sense for multiples of 16, where every fourth power is 0 or 1 mod 16. The
merged proof for the former edition (by @rexmhall09, upstream PR 30392) is a disproof that
uses the misprint (n = 41, where
a(41) ≤ 1). The site's review flagged this and names 0 (mod 16) as the intended residue; the
site's problem text states the conjecture in this corrected form.

Earlier work. The entry cites Parnami, Agrawal and Rajwade, On the 4-power Stufe of a field,
Rend. Circ. Mat. Palermo (2) 30 (1981), who proved that for a prime p > 29, a(p) = 1 if
p ≡ 1 (mod 8) and a(p) = 2 otherwise. The conjecture for all n is a comment in the entry (entry by Charles R Greathouse IV,
2013) with no proof recorded there. A complete paper proof for every modulus,
without Lean, was published earlier by @mariebks in upstream issue 183917 (2026-12-02): the
exact value s(n) = max(2^min(e,4) - 1, c(p) for odd p dividing n) with c(5) = 4, c(29) = 3,
c(p) = 1 for p ≡ 1 (mod 8) and 2 otherwise, which contains the corrected conjecture. The
mathematics of the conjecture is therefore theirs. @oniondas had also already proved it in Lean
(github.com/oniondas/matrices-mod-n-conjectures, commit ebb9fdab, 2026-11-28,
OeisConjectures/A227784.lean, `level_eq_fifteen_iff`, `level_eq_seven_iff`, `level_le_four`; the
same file is in oniondas/oeis-counting-conjectures); that file was not compiled here. Only this
Lean statement and its Lean proof are claimed. The proof goes by the same steps as the part of that issue that gives the uniform bound. It does
not use the 1981 theorem: for
an odd prime p the Cauchy-Davenport theorem shows that every residue mod p is a sum of four
fourth powers; such a representation of -1 lifts to every power of p; mod 2^e with e ≥ 4
every residue that is 1 mod 16 is a fourth power, so -1 is fourteen ones plus one more
fourth power; the Chinese remainder theorem combines the prime powers; and the lower bounds
7 and 15 come from reduction mod 8 and mod 16.
-/

namespace OMA.S_oeis_a227784_c2

/-- The least number of fourth powers whose sum is minus one modulo `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ x : Fin k → ZMod n, ∑ i, (x i) ^ 4 = -1}

theorem main : ∀ n : ℕ, 0 < n →
    (n % 16 = 0 → a n = 15) ∧ (n % 16 = 8 → a n = 7) ∧
    (n % 16 ≠ 0 → n % 16 ≠ 8 → a n ≤ 4) := by
  sorry

end OMA.S_oeis_a227784_c2
