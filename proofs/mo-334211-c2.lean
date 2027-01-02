import OMAStatements.S_mo_334211_c2
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_mo_334211_c2

private lemma recoverCoeff {X : Type} (U : X → Prop) (s f : X → ℤ)
    (hf : relative U f) (x : X) : extend (pl U s f) x = s x * f x := by
  by_cases h : U x
  · simp [extend, h, hf x h]
  · simp [extend, h, pl]

private lemma invPL {X : Type} (U : X → Prop) (s : X → ℤ)
    (hs : ∀ x, s x * s x = 1) (c : Blocks U) :
    ∃! f, relative U f ∧ pl U s f = c := by
  refine ⟨fun x => s x * extend c x, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    simp [extend, hx]
  · funext x
    simp [pl, extend, x.property, ← mul_assoc, hs]
  · rintro g ⟨hg, hc⟩
    funext x
    rw [← hc, recoverCoeff U s g hg, ← mul_assoc, hs, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_334211_c2.main := by
  intro X Y inst I U B V s t hUB hface hs ht
  refine ⟨invPL U s hs, invPL V t ht, ?_, ?_⟩
  · intro f hf
    constructor
    · intro y hy
      apply Finset.sum_eq_zero
      intro x _
      by_cases h : I y x = 0
      · rw [h, zero_mul]
      · rw [hf x (hface y x hy h), mul_zero]
    · funext y
      simp only [dualBoundary, pl, d, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [recoverCoeff U s f hf]
      calc
        _ = (s x * s x) * (t y.val * (I y.val x * f x)) := by ring
        _ = _ := by rw [hs, one_mul]
  · intro f hf
    refine ⟨fun x hx => hf x (hUB x hx), ?_⟩
    funext x
    exact (recoverCoeff B s f hf x.val).symm
