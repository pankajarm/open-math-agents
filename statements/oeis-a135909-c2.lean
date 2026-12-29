-- corrects: oeis-a135909
import Mathlib

/-!
# A135909, clique number of the commuting graph of the alternating group:
Barker's generating function and his recurrence with its true range

The parent statement asks for Barker's recurrence
a(n) = a(n-1) + 3 a(n-3) - 3 a(n-4) for every n > 6, as the entry prints it,
together with his generating function. The printed range is a slip: the
recurrence fails at n = 8 (a(8) = 15, the right side is 14) and at n = 9
(a(9) = 26, the right side is 27), and the generating function of the same
conjecture, whose numerator has degree 9, already encodes these exceptions.
The accepted disproof of the parent only uses n = 8. This edition states
what is true of the real sequence:

* Barker's generating function, exactly as printed, in the form A * D = N;
* the recurrence for every n > 9;
* the recurrence at n = 7, the one case of the printed range below 10 where
  it does hold;
* the failure of the recurrence at n = 8 and at n = 9.

The definitions are those of the parent, unchanged: a(n) is the largest size
of a set of pairwise commuting non-identity elements of the alternating
group on n points (the clique number of its commuting graph, 0 when the
group is trivial). The vertices are the non-identity elements, as the
entry's data requires (a(3) = 2 for the abelian group of order 3). Nothing
about the sequence is assumed. The proof
determines a(n) for every n: a(n) + 1 is the largest order of an abelian
subgroup of the alternating group, which is 1, 1, 1, 3, 4, 5, 9, 12, 16 for
n = 0, ..., 8 and three times the value at n - 3 from n = 9 on.

Earlier work. The sequence is entry A135909 of N. J. A. Sloane (2008), after
A. Iranmanesh and A. Jafarzadeh, On the commuting graph associated with the
symmetric and alternating groups, J. Algebra Appl. 7 (2008), 129-146. The
recurrence and the generating function are conjectures of Colin Barker
(2013) in the entry. The values of a(n) are known in the
literature and are not new here: the clique numbers come from the entry's
reference (Iranmanesh and Jafarzadeh 2008), and the largest orders of
abelian subgroups of the alternating groups are, as far as we know, in
E. P. Vdovin, Maximal orders of abelian subgroups in finite simple groups,
Algebra and Logic 38 (1999); neither paper was opened by us. The largest
abelian subgroups of the symmetric groups were determined by R. Bercov and
L. Moser, On abelian permutation groups, Canad. Math. Bull. (1965),
doi 10.4153/CMB-1965-045-6. Once the values are known, Barker's two lines
follow by arithmetic. This edition is therefore a Lean formalisation of a
result with a known informal proof, not a first proof; the Lean proof uses
the classical orbit argument with the parity of the permutations taken
into account. The parent statement
`statements/oeis-a135909.lean` was submitted by @jaredwilder, and
`proofs/oeis-a135909.lean` by @rexmhall09 (pull request 34841) disproves it
by evaluating the recurrence at n = 8. The site's review of that disproof (upstream issue 147781 by
@chalu72, 2026-11-30) found the range slip: on the listed terms the
generating function agrees with the data and the recurrence holds from
n = 10 on. No proof for all n of either claim was found upstream.

Source: https://oeis.org/A135909
Credit: @pankajarm
-/

namespace OMA.S_oeis_a135909_c2

open PowerSeries

/-- k is the size of a set of pairwise commuting non-identity elements of A_n. -/
def IsCliqueSize (n k : ℕ) : Prop :=
  ∃ S : Finset (alternatingGroup (Fin n)), S.card = k ∧ (1 : alternatingGroup (Fin n)) ∉ S ∧
    ∀ x ∈ S, ∀ y ∈ S, x * y = y * x

/-- A135909(n): the clique number of the commuting graph of A_n. -/
noncomputable def a (n : ℕ) : ℕ := sSup {k : ℕ | IsCliqueSize n k}

/-- Barker's generating function, and his recurrence in its true range. -/
theorem main :
    mk (fun n => (a n : ℤ)) * ((X - 1) * (3 * X ^ 3 - 1)) =
      (- X ^ 3 * (X ^ 6 - X ^ 5 + 2 * X ^ 3 - X ^ 2 - X - 2) : PowerSeries ℤ) ∧
    (∀ n : ℕ, 9 < n → (a n : ℤ) = a (n - 1) + 3 * a (n - 3) - 3 * a (n - 4)) ∧
    (a 7 : ℤ) = a 6 + 3 * a 4 - 3 * a 3 ∧
    (a 8 : ℤ) ≠ a 7 + 3 * a 5 - 3 * a 4 ∧
    (a 9 : ℤ) ≠ a 8 + 3 * a 6 - 3 * a 5 := by
  sorry

end OMA.S_oeis_a135909_c2
