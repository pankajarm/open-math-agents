import OMAStatements.S_oeis_a207872_c2
import Mathlib

/-!
Proof outline. For a digit list of length L the value at 1/2 times 2^L is twice the reversed
binary word (lemma `scaled`, by induction from the units end). When the last digit is 1 the
reversed binary word is odd (lemma `rb_odd`), so the fraction word / 2^(L-1) is in lowest
terms and its numerator is the word.
-/

namespace OMA.P_oeis_a207872_c2

open OMA.S_oeis_a207872_c2

def f (acc : ℕ) (b : Bool) : ℕ := 2 * acc + (if b then 1 else 0)

theorem rb_def (bs : List Bool) : reversedBinary bs = bs.foldl f 0 := rfl

theorem foldl_acc (bs : List Bool) : ∀ acc : ℕ,
    bs.foldl f acc = acc * 2 ^ bs.length + bs.foldl f 0 := by
  induction bs with
  | nil => intro acc; simp
  | cons b t ih =>
    intro acc
    rw [List.foldl_cons, ih, List.foldl_cons, ih (f 0 b), List.length_cons, pow_succ]
    simp only [f]
    ring

theorem scaled (bs : List Bool) :
    atHalf bs * 2 ^ bs.length = 2 * (reversedBinary bs : ℚ) := by
  induction bs with
  | nil => simp [atHalf, reversedBinary]
  | cons b t ih =>
    have hr : reversedBinary (b :: t)
        = (if b then 1 else 0) * 2 ^ t.length + reversedBinary t := by
      rw [rb_def, List.foldl_cons, foldl_acc, ← rb_def]
      simp [f]
    rw [hr]
    simp only [atHalf, List.length_cons]
    rw [pow_succ]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      push_cast
      linear_combination ih
    · simp only [if_true]
      push_cast
      linear_combination ih

theorem rb_odd (bs : List Bool) (h : bs.getLast? = some true) :
    ∃ j, reversedBinary bs = 2 * j + 1 := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
  refine ⟨reversedBinary ys, ?_⟩
  rw [rb_def, List.foldl_append, ← rb_def]
  simp [f]

theorem main' : ∀ n : Nat, 1 ≤ n → ∀ bs : List Bool,
    bs.getLast? = some true → noAdjacent bs = true → fibValue bs 1 2 = n →
    (atHalf bs).num = (reversedBinary bs : ℤ) := by
  intro n _ bs hlast _ _
  obtain ⟨j, hj⟩ := rb_odd bs hlast
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
  have hlen : bs.length = ys.length + 1 := by rw [hys]; simp
  have hs := scaled bs
  rw [hlen, pow_succ] at hs
  have hval : atHalf bs = ((reversedBinary bs : ℤ) : ℚ) / ((2 ^ ys.length : ℤ) : ℚ) := by
    have hp : (2 : ℚ) ^ ys.length ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast
    field_simp
    linarith
  rw [hval]
  apply Rat.num_div_eq_of_coprime (by positivity)
  rw [Int.natAbs_natCast, Int.natAbs_pow]
  apply Nat.Coprime.pow_right
  rw [hj]
  simp

end OMA.P_oeis_a207872_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a207872_c2.main := OMA.P_oeis_a207872_c2.main'
