import OMAStatements.S_mo_122616_c2
import Mathlib

namespace MO122616C2
open OMA.S_mo_122616_c2

theorem steps_pos (a b : ℕ) (hb : 0 < b) : steps a b = 1 + steps b (a % b) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [steps]

theorem steps_zero (a : ℕ) : steps a 0 = 0 := by rw [steps]

theorem lame : ∀ b a : ℕ, 0 < b → b < a →
    Nat.fib (steps a b + 2) ≤ a ∧ Nat.fib (steps a b + 1) ≤ b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb hba
    rw [steps_pos a b hb]
    by_cases hr : a % b = 0
    · rw [hr, steps_zero]
      simp
      constructor
      · have : Nat.fib 3 = 2 := by decide
        rw [this]; omega
      · have : Nat.fib 2 = 1 := by decide
        omega
    · have hr0 : 0 < a % b := Nat.pos_of_ne_zero hr
      have hrb : a % b < b := Nat.mod_lt _ hb
      obtain ⟨h1, h2⟩ := ih (a % b) hrb b hr0 hrb
      have hsum : b + a % b ≤ a := by
        have := Nat.div_add_mod a b
        have hq : 1 ≤ a / b := (Nat.one_le_div_iff hb).mpr hba.le
        nlinarith
      refine ⟨?_, ?_⟩
      · rw [show 1 + steps b (a % b) + 2 = steps b (a % b) + 1 + 2 by ring, Nat.fib_add_two]
        rw [show steps b (a % b) + 1 + 1 = steps b (a % b) + 2 by ring]
        omega
      · rw [show 1 + steps b (a % b) + 1 = steps b (a % b) + 2 by ring]
        exact h1

theorem fib_lt (k : ℕ) : Nat.fib (k + 2) < Nat.fib (k + 3) := by
  have h := Nat.fib_add_two (n := k + 1)
  rw [show k + 1 + 2 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring] at h
  have : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
  omega

end MO122616C2

theorem OMA.solution : type_of% @OMA.S_mo_122616_c2.main := by
  refine ⟨fun a b hb hba => MO122616C2.lame b a hb hba, ?_⟩
  intro k
  induction k with
  | zero =>
    rw [MO122616C2.steps_pos _ _ (by decide)]
    simp [Nat.fib, MO122616C2.steps_zero]
  | succ k ih =>
    have hpos : 0 < Nat.fib (k + 1 + 2) := Nat.fib_pos.mpr (by omega)
    rw [MO122616C2.steps_pos _ _ hpos]
    have hmod : Nat.fib (k + 1 + 3) % Nat.fib (k + 1 + 2) = Nat.fib (k + 2) := by
      rw [show k + 1 + 3 = (k + 2) + 2 by ring, Nat.fib_add_two,
        show k + 2 + 1 = k + 1 + 2 by ring, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by have := MO122616C2.fib_lt k; rwa [show k + 3 = k + 1 + 2 by ring] at this)
    rw [hmod, show k + 1 + 2 = k + 3 by ring, ih]
    ring
