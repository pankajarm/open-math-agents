-- corrects: mo-57962
import Mathlib

/-!
# Matrix normalization for constant row and column sums

Source: https://mathoverflow.net/questions/57962
Credit: @pankajarm

The source takes an m × n matrix M with strictly positive entries and wants to multiply each row
i by a real factor l i and each column j by a real factor a j so that the matrix N with entries
N i j = l i * a j * M i j has all row sums equal to 1/m and all column sums equal to 1/n. It asks
for a general formula valid for all m and n. What counts as a solution is a general closed formula,
or an algorithm with a proof that the required factors exist and are found. The source notes that
one of the m + n factors may be fixed freely.

The theorem below gives the algorithm, for every m ≥ 1, every n ≥ 1 and every strictly positive M.
The algorithm is the alternate normalization of rows and columns (the Sinkhorn iteration): start
with all column factors equal to 1; in each round choose the row factors that make every row sum
1/m (`rowFac`), then the column factors that make every column sum 1/n (`colFac`). The theorem
states two things.

1. The column factors `iter M k` of this iteration converge, as k tends to infinity, to a limit a,
   and the limit a together with the row factors `rowFac M a` is a solution: all factors are
   positive, every row sum of N is 1/m and every column sum of N is 1/n. In particular a solution
   exists.
2. The solution is unique up to the one free factor of the source: if (l, a) and (l', a') are two
   solutions then l' = c * l and a' = a / c for one real c > 0. So the matrix N is the same for all
   solutions.

The former edition treated only the case m = n = 2, which the source says its author can already
do; the question is the general case. That edition has no m and no n in it.

Scope decisions.
- No closed formula in terms of the entries of M is stated; the edition gives the second kind of
  solution the problem text allows, an algorithm with proof. The algorithm is given as a limit, so
  it finds the factors to any accuracy; it does not stop after finitely many steps.
- The source says to multiply by real values. Here the factors are required to be positive, as in
  the site's problem text (positive row factors and column factors). This matters only for
  uniqueness: changing the sign of all l i and all a j keeps N.
- m ≥ 1 and n ≥ 1 are assumed (for m = 0 or n = 0 there is no matrix entry and 1/m or 1/n has no
  meaning). Rows and columns are indexed by Fin m and Fin n.

Earlier work. The source page has no answer; a comment by alex (2011) names this the matrix
scaling problem and points to its literature. The result is classical: the existence of the
factors, the uniqueness of N and the convergence of the alternate normalization of rows and
columns go back to R. Sinkhorn (Ann. Math. Statist. 35 (1964) 876-879, for square matrices;
Amer. Math. Monthly 74 (1967) 402-405, for prescribed row and column sums). @AndrewG179's upstream
batch PR 171751 (opened 2026-12-01, merged 2026-12-02; its mo-57962 files did not land on main) has
a Lean statement with proof of the existence of positive factors. What this edition adds is a Lean
proof of the convergence of the iteration and of the uniqueness up to the free factor; the
mathematics is Sinkhorn's.
PythonProgrammer77 also published a written answer on 2026-12-27 (github.com/PythonProgrammer77/open-math-agents, commit
c18882488b44, research/LTS-2026-12-27-Hundred/notes/mo-57962.md): existence and uniqueness of the
factors for every positive rectangular matrix by a strictly convex minimization, and convergence of
the alternate normalization by coordinate descent. Only the Lean proof is ours.
-/

namespace OMA.S_mo_57962_c2

open Filter Topology

/-- `IsScaling M l a`: the row factors `l` and the column factors `a` are positive, and the matrix
with entries `l i * a j * M i j` has every row sum equal to `1/m` and every column sum equal to
`1/n`. -/
def IsScaling {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (l : Fin m → ℝ) (a : Fin n → ℝ) : Prop :=
  (∀ i, 0 < l i) ∧ (∀ j, 0 < a j) ∧
    (∀ i, ∑ j, l i * a j * M i j = 1 / (m : ℝ)) ∧ (∀ j, ∑ i, l i * a j * M i j = 1 / (n : ℝ))

/-- The row factors that make every row sum equal to `1/m`, for given column factors `a`:
`rowFac M a i = 1 / (m * ∑ j, M i j * a j)`. -/
noncomputable def rowFac {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (a : Fin n → ℝ) : Fin m → ℝ :=
  fun i => 1 / ((m : ℝ) * ∑ j, M i j * a j)

/-- The column factors that make every column sum equal to `1/n`, for given row factors `l`:
`colFac M l j = 1 / (n * ∑ i, l i * M i j)`. -/
noncomputable def colFac {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (l : Fin m → ℝ) : Fin n → ℝ :=
  fun j => 1 / ((n : ℝ) * ∑ i, l i * M i j)

/-- The column factors after `k` rounds of the alternate normalization, started from all column
factors equal to `1`. One round: normalize the rows, then the columns. -/
noncomputable def iter {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℕ → Fin n → ℝ
  | 0 => fun _ => 1
  | k + 1 => colFac M (rowFac M (iter M k))

theorem main : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n →
    (∀ i j, 0 < M i j) →
    (∃ a : Fin n → ℝ, (∀ j, Tendsto (fun k => iter M k j) atTop (𝓝 (a j))) ∧
      IsScaling M (rowFac M a) a) ∧
    (∀ (l l' : Fin m → ℝ) (a a' : Fin n → ℝ), IsScaling M l a → IsScaling M l' a' →
      ∃ c : ℝ, 0 < c ∧ (∀ i, l' i = c * l i) ∧ (∀ j, a' j = a j / c)) := by
  sorry

end OMA.S_mo_57962_c2
