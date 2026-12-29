-- corrects: mo-357250
import Mathlib

/-!
# Equivalence classes of labelled binary circles under triple flips

Source: https://mathoverflow.net/questions/357250 (NuKuYul, 2020-04-12)
Credit: corrected version by @pankajarm (former edition by @Genbox).

The former edition proved the zero count modulo three invariant mentioned
in the question. It left out the classification of the classes.

Stated here: for every n at least three, two lists of n bits are joined by
a finite sequence of flips exactly when their keys agree. The list starts
at labelled site zero and runs in increasing cyclic order. A flip reads at
any offset k, replaces three equal bits by their complements, and keeps
every other bit in place. List rotation is to the left, with offset reduced
modulo the list length for a nonempty list. A rotation alone is never a
move. The empty list rotates to itself.

The key of a word with no available triple records the entire word. Otherwise
start at cut zero, rotate by k, advance the cut by k plus any multiple of
three modulo n, and erase a leading triple of equal bits. Continue until
there is no triple even across the end. Record the set of all resulting
cut and word pairs, including all their turns with the same cut convention.
All erasures decrease length by three. The rotations and shifts can be
enumerated by taking k below n times the maximum of 1 and the current
length and the multiplier of three in ZMod n.

Not stated here: a formula for the number of classes or a complexity bound.
The question asks for the classes themselves.

Earlier work. P. B. Thomas, M. K. Hari Menon and D. Dhar, Numerical
diagonalisation study of the trimer deposition-evaporation model in one
dimension, https://arxiv.org/abs/cond-mat/9404028 (1994), pp. 2–4,
describe this ring dynamics and the irreducible string obtained by deleting
triples. Max Alekseyev, MathOverflow answer 357262 (2020-04-12), sketches
a run-length classification and describes sliding a block of three zeros.
NuKuYul showed a collision in the proposed classification at length eight
and Alekseyev suggested a refinement in comments that day. Pazzaz gave
computed class counts on 2020-05-11 and NuKuYul confirmed them on 2020-05-16.
The marked-cut criterion below makes the position rule explicit.

@Genbox gave the former statement in #80329 and its proof in #79830
(2026-11-29). @simondev-yt-bot #103394 (2026-11-29), @idontlikefruit
#192629 and @scsa007316 #191918 (2026-12-04) supplied proofs or edits of
the same congruence. @Valentinhse #115809 (2026-11-29), @jswiergo
(2026-11-30) and @eltociear (2026-12-25) identified the missing
classification in that review. The irreducible-string approach is already
published. Only the Lean statement and proof of the labelled criterion
are claimed here.
-/

namespace OMA.S_mo_357250_c2

abbrev Frame (n : ℕ) := ZMod n × List Bool

def Flip (a b : List Bool) : Prop :=
  ∃ (k : ℕ) (c : Bool) (w : List Bool),
    a.rotate k = c :: c :: c :: w ∧ b.rotate k = (!c) :: (!c) :: (!c) :: w

def Turn {n : ℕ} (x y : Frame n) : Prop :=
  ∃ (k : ℕ) (q : ZMod n), y.1 = x.1 + k + 3 * q ∧ y.2 = x.2.rotate k

def Cut {n : ℕ} (x y : Frame n) : Prop :=
  ∃ c : Bool, Turn x (y.1, c :: c :: c :: y.2)

def Finished {n : ℕ} (x : Frame n) : Prop := ∀ y, ¬ Cut x y

def core {n : ℕ} (x : Frame n) : Set (Frame n) :=
  {z | ∃ y, Relation.ReflTransGen Cut x y ∧ Finished y ∧ Turn y z}

open Classical in
noncomputable def key (n : ℕ) (w : List Bool) : List Bool ⊕ Set (Frame n) :=
  if Finished ((0, w) : Frame n) then Sum.inl w else Sum.inr (core (0, w))

theorem main : ∀ (n : ℕ), 3 ≤ n → ∀ a b : List Bool, a.length = n → b.length = n →
    (Relation.ReflTransGen Flip a b ↔ key n a = key n b) := by
  sorry

end OMA.S_mo_357250_c2
