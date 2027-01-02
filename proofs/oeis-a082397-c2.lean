import OMAStatements.S_oeis_a082397_c2
import Mathlib.Tactic.Ring

open OMA.S_oeis_a082397_c2

private def diff (a : Nat → Int) (n : Nat) := a (n+1)-a n

private theorem telescope (a : Nat → Int) (ha : a 0 = 0) (n : Nat) :
    prefixSum (diff a) n = a n := by
  induction n with
  | zero => exact ha.symm
  | succ n ih =>
    rw [prefixSum, ih, diff]
    omega

private theorem recover (a b : Nat → Int) (h : ∀ n, prefixSum b n = a n) :
    b = diff a := by
  funext i
  have e := h (i+1)
  rw [prefixSum, h] at e
  unfold diff
  omega

private theorem identity (a : Nat → Int) (m : Nat) :
    ((m : Int)+6)*diff a (m+3) - ((m : Int)+4)*(2*diff a (m+2) + 3*diff a (m+1)) =
    ((m : Int)+4+2)*a (m+4) - (3*((m : Int)+4)+2)*a (m+3) -
      ((m : Int)+4)*a (m+2) + 3*((m : Int)+4)*a (m+1) := by
  simp only [diff, Nat.add_assoc, Nat.reduceAdd]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a082397_c2.main := by
  intro a h₀ h₁ h₂ h₃
  constructor
  · intro hm
    refine ⟨diff a, ⟨?_, telescope a h₀⟩, fun b hb => recover a b hb.2⟩
    refine ⟨by simp [diff,h₀,h₁], by simp [diff,h₁,h₂],
      by simp [diff,h₂,h₃], ?_⟩
    intro m
    apply sub_eq_zero.mp
    rw [identity]
    exact hm m
  · rintro ⟨b,⟨hb,he⟩,_⟩
    have := recover a b he
    subst b
    intro m
    dsimp only
    rw [← identity, hb.2.2.2 m, sub_self]
