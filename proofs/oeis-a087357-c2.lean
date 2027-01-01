import OMAStatements.S_oeis_a087357_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a087357_c2

private theorem agree (x y : List Nat) (p : Nat) (seen : List Nat)
    (hx : valid p seen x) (hy : valid p seen y) :
    ∃ t, x ++ t = y ∨ y ++ t = x := by
  induction x generalizing y p seen with
  | nil => exact ⟨y, Or.inl rfl⟩
  | cons e es ih =>
    cases y with
    | nil => exact ⟨e :: es, Or.inr rfl⟩
    | cons f fs =>
      rw [valid] at hx hy
      have hef : e = f := by
        rcases Nat.lt_trichotomy e f with h | h | h
        · rcases hy.2.2.1 ⟨e,h⟩ with he | he
          · exact (hx.1 he).elim
          · exact (he hx.2.1).elim
        · exact h
        · rcases hx.2.2.1 ⟨f,h⟩ with hf | hf
          · exact (hy.1 hf).elim
          · exact (hf hy.2.1).elim
      subst f
      obtain ⟨t,ht⟩ := ih fs (p+2^e) (e :: seen) hx.2.2.2 hy.2.2.2
      exact ⟨t,ht.imp (congrArg (List.cons e)) (congrArg (List.cons e))⟩

private theorem primeTest (p : Nat) : Nat.Prime p ↔
    2 ≤ p ∧ ∀ m : Fin (Nat.sqrt p + 1), 2 ≤ m.val → ¬ m.val ∣ p := by
  rw [Nat.prime_def_le_sqrt]
  constructor
  · intro h
    exact ⟨h.1,fun m hm => h.2 m.val hm (Nat.le_of_lt_succ m.isLt)⟩
  · intro h
    exact ⟨h.1,fun m hm hle => h.2 ⟨m,Nat.lt_succ_of_le hle⟩ hm⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a087357_c2.main := by
  refine ⟨?_, ?_, fun x y => agree x y 2 []⟩
  · simp only [firstTen, valid, primeTest]
    repeat' apply And.intro
    all_goals decide +kernel
  · decide
