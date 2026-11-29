import Mathlib

/-! On the eventually regular monoids and generally regular monoids.
Source: https://mathoverflow.net/questions/260612
The question defines a monoid `S` to be *eventually regular* if every `s : S` has a power
`s ^ n` with `s ^ n = s ^ n * x * s ^ n` for some `x : S`, and *generally regular* if every
`s : S` has a power `s ^ n` with `s ^ n = s ^ n * x * s` for some `x : S`.  It recalls that
eventually regular implies generally regular and asks whether the converse holds: is it true
to say that a generally regular monoid is an eventually regular monoid?  `main` states that
converse for every monoid, with the two properties as the predicates defined below.
Convention: the exponent `n` is a positive natural number (`0 < n`), as usual for powers in
semigroup theory; with `n = 0` allowed both notions would hold trivially in every monoid
(take `x = 1`), which is plainly not what is meant. -/
namespace OMA.S_mo_260612

/-- Every element `s` has a positive power `s ^ n` such that `s ^ n = s ^ n * x * s ^ n`
for some `x`. -/
def EventuallyRegular (S : Type) [Monoid S] : Prop :=
  ∀ s : S, ∃ n : ℕ, 0 < n ∧ ∃ x : S, s ^ n = s ^ n * x * s ^ n

/-- Every element `s` has a positive power `s ^ n` such that `s ^ n = s ^ n * x * s`
for some `x`. -/
def GenerallyRegular (S : Type) [Monoid S] : Prop :=
  ∀ s : S, ∃ n : ℕ, 0 < n ∧ ∃ x : S, s ^ n = s ^ n * x * s

theorem main : ∀ (S : Type) [Monoid S], GenerallyRegular S → EventuallyRegular S := by sorry

end OMA.S_mo_260612
