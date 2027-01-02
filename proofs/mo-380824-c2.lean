import OMAStatements.S_mo_380824_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

open OMA.S_mo_380824_c2

private theorem frob {R : Type} [CommRing R] (h : (1:R) + 1 = 0) (x : R) (n : Nat) :
    (1+x)^(2^n : Nat) = 1 + x^(2^n : Nat) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, pow_mul, ih, pow_mul]
    calc
      _ = 1 + (x^(2^n : Nat))^2 + (1+1) * x^(2^n : Nat) := by ring
      _ = _ := by rw [h, zero_mul, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_380824_c2.main := by
  intro K R _ _ u t char2 eq c one rest succ Q _ π nil agree
  have lead (k : Nat) : c ((u:R)^k) k = 1 ∧ ∀ j, k < j → c ((u:R)^k) j = 0 := by
    induction k with
    | zero =>
      rw [pow_zero]
      refine ⟨one, ?_⟩
      rintro (_ | j) h
      · omega
      · exact rest j
    | succ k ih =>
      rw [pow_succ]
      constructor
      · rw [succ, ih.1, ih.2 _ (by omega), zero_add]
      · rintro (_ | j) h
        · omega
        · rw [succ, ih.2 _ (by omega), ih.2 _ (by omega), add_zero]
  have visible (k : Nat) (hk : 0 < k) : (π k (u:R))^k ≠ 1 := by
    intro bad
    rw [← map_pow, ← map_one (π k)] at bad
    have e := agree k _ _ bad k le_rfl
    rw [(lead k).1] at e
    cases k with
    | zero => omega
    | succ k => exact one_ne_zero (e.trans (rest k))
  refine ⟨?_, ?_, visible⟩
  · intro k hk bad
    apply visible k hk
    have valPow (m : Nat) : ((u^m : Rˣ) : R) = (u:R)^m := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, Units.val_mul, ih, pow_succ]
    rw [← map_pow, ← valPow, bad, Units.val_one, map_one]
  · intro n
    have lt : n + 1 ≤ 2^n := by
      induction n with
      | zero => decide
      | succ n ih => rw [Nat.pow_succ]; omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le lt
    rw [← map_pow, eq, frob char2, map_add, map_one, map_pow, hk, pow_add, nil,
      zero_mul, add_zero]
