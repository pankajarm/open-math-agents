import OMAStatements.S_mo_162182
import Mathlib
-- Credit: @pankajarm

namespace OMA.X237w1P162182
open OMA.S_mo_162182

theorem pow_eq {V : Type} (z : V) (r : Nat) (f : Nat → V) (hf : ∀ i, r < i → f i = z) :
    ∀ n i, power z r f n i = if n ≤ i ∧ i ≤ r then f (i-n) else z := by
  intro n
  induction n with
  | zero =>
    intro i
    simp only [power, Nat.zero_le, true_and, Nat.sub_zero]
    split_ifs with h
    · rfl
    · exact hf i (by omega)
  | succ n ih =>
    intro i
    simp only [power, mulH, ih]
    by_cases h1 : 0 < i ∧ i ≤ r
    · rw [if_pos h1]
      by_cases h2 : n ≤ i - 1 ∧ i - 1 ≤ r
      · rw [if_pos h2, if_pos (by omega)]
        congr 1; omega
      · rw [if_neg h2, if_neg (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

end OMA.X237w1P162182

open OMA.S_mo_162182 in
theorem OMA.solution : type_of% @OMA.S_mo_162182.main := by
  intro V z r
  refine ⟨fun f hf => OMA.X237w1P162182.pow_eq z r f hf, ?_⟩
  have hs0 : ∀ f : slice z r 0, ∀ i, r < i → f.val i = z := fun f i h => f.2 i (Or.inr h)
  have hL : ∀ f : slice z r 0, ∀ i, power z r f.val r i = if i = r then f.val 0 else z := by
    intro f i
    rw [OMA.X237w1P162182.pow_eq z r f.val (hs0 f)]
    by_cases h : i = r
    · subst h; simp
    · rw [if_neg (by omega), if_neg h]
  let L : slice z r 0 → slice z r r := fun f => ⟨power z r f.val r, fun i hi => by
    rw [hL]; rcases hi with hi | hi
    · rw [if_neg hi]
    · rw [if_neg (by omega)]⟩
  let I : slice z r r → slice z r 0 := fun g => ⟨fun i => if i = 0 then g.val r else z,
    fun i hi => by
      rcases hi with hi | hi
      · simp [hi]
      · simp only; rw [if_neg (by omega)]⟩
  refine ⟨L, I, fun f => rfl, fun g => by simp [I], ?_, ?_⟩
  · intro f
    apply Subtype.ext
    funext i
    show (if i = 0 then power z r f.val r r else z) = f.val i
    by_cases h : i = 0
    · subst h; rw [if_pos rfl, hL, if_pos rfl]
    · rw [if_neg h, f.2 i (Or.inl h)]
  · intro g
    apply Subtype.ext
    funext i
    show power z r (I g).val r i = g.val i
    rw [hL]
    by_cases h : i = r
    · subst h; simp [I]
    · rw [if_neg h, g.2 i (Or.inl h)]
