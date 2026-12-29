-- corrects: mo-380253
import Mathlib

/-!
Source: https://mathoverflow.net/questions/380253
Credit: corrected version by @pankajarm (former edition by @caa1982).

The former edition checked the product evaluation only for n = 1
through 5. It omitted the combinatorial connection to plane partitions.

Stated here: for every n, the ternary-tree Hankel determinant counts
cyclically symmetric transpose complement plane partitions of the
2n by 2n by 2n box, by way of a family of nonintersecting paths.
A plane partition is a set of cubes closed downwards in all coordinates
0 through 2n-1. Rotation cycles the axes. Transpose complement means
that reversing all axes and exchanging the first two takes the set
to its complement. The path indexed by i, 0 <= i < n, runs from
time -i to time i. Its height starts at i, increases by one at the
times in its step set, and ends at 2i. The paths have strictly increasing
heights at each common time in order of their indices. The step sets
encode the boundaries of nested order ideals. The middle determinant
has entries binom(i+j,2j-i), with a negative lower index interpreted
as zero. The tree numbers use rational division, with T_0 = 1.
All counts are taken in the naturals and cast to the rationals.
The empty box and empty family each have one configuration.

Not stated here: the separate factorial evaluation of the determinant,
or a new enumeration of core partitions. The question asks for the
combinatorial connection.

Earlier work. Mills, Robbins and Rumsey give the plane partition
determinant, and Gessel and Xin, The Generating Function of Ternary
Trees and Continued Fractions (2005, arXiv:math/0505217), prove the
determinant transformation in Section 4, equations (1.7) and (4.5).
The path interpretation is also described in arXiv:math-ph/0611012,
Section 3.2. Sam Hopkins suggested a path interpretation in his
MathOverflow comment of 2021-01-03. Genbox supplied the finite
statement in PR 87964, and caa1982 and Genbox attempted finite proofs
in PRs 89068 and 90958 (all 2026-11-29). UberMetroid in PR 148956
(2026-11-30), joseantoniovegaruiz2 in PR 174819 (2026-12-01) and
astrosumit-051 in PR 223569 (2026-12-07) gave finite checks.
jswiergo reported the omission in issue 126526 (2026-11-30), with
checks by WorldianAI (2026-12-01), poyih (2026-12-03) and eltociear
(2026-12-25). The result is already published. Only this Lean
statement and its Lean proof are claimed here.
-/

namespace OMA.S_mo_380253_c2
open Finset

def T (m : ℕ) : ℚ := (Nat.choose (3*m) m : ℚ) / (2*m+1)

abbrev Cube (n : ℕ) := Fin (2*n) × Fin (2*n) × Fin (2*n)

def rev {n : ℕ} (x : Fin (2*n)) : Fin (2*n) := x.rev

def partition {n : ℕ} (C : Finset (Cube n)) : Prop :=
  (∀ p ∈ C, ∀ q, q ≤ p → q ∈ C) ∧
  (∀ x y z, (x,y,z) ∈ C ↔ (y,z,x) ∈ C) ∧
  ∀ x y z, (x,y,z) ∈ C ↔ (rev y, rev x, rev z) ∉ C

noncomputable def steps (i j : ℕ) : Finset (Finset ℤ) :=
  if i ≤ 2*j then (Ico (-(i:ℤ)) (j:ℤ)).powersetCard (2*j-i) else ∅

def height (i : ℕ) (p : Finset ℤ) (t : ℤ) : ℤ :=
  i + ((p.filter (fun x => x < t)).card : ℤ)

def ordered {n : ℕ} (p : Fin n → Finset ℤ) : Prop :=
  ∀ i j, i < j → ∀ t : ℤ, -(i.val:ℤ) ≤ t → t ≤ i.val →
    height i.val (p i) t < height j.val (p j) t

open Classical in
theorem main : ∀ n : ℕ,
    (Matrix.of fun i j : Fin n => T (i.val+j.val)).det =
      (Matrix.of fun i j : Fin n =>
        if i.val ≤ 2*j.val then ((i.val+j.val).choose (2*j.val-i.val) : ℚ) else 0).det ∧
    (Matrix.of fun i j : Fin n =>
        if i.val ≤ 2*j.val then ((i.val+j.val).choose (2*j.val-i.val) : ℚ) else 0).det =
      ((Fintype.piFinset (fun i : Fin n => steps i.val i.val)).filter ordered).card ∧
    ((Fintype.piFinset (fun i : Fin n => steps i.val i.val)).filter ordered).card =
      ((univ : Finset (Cube n)).powerset.filter partition).card := by
  sorry

end OMA.S_mo_380253_c2
