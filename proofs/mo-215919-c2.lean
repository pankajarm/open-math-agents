import OMAStatements.S_mo_215919_c2
import Mathlib

namespace FactRefl
open Nat

/-- Splitting `(p - 1)!` at `a`, with the upper factors read as negatives mod `p`. -/
private lemma split (p : ℕ) [Fact p.Prime] : ∀ b a : ℕ, a + b = p - 1 →
    ((a ! : ℕ) : ZMod p) * (-1) ^ b * ((b ! : ℕ) : ZMod p) = (((p - 1)! : ℕ) : ZMod p) := by
  intro b
  induction b with
  | zero => intro a h; simp at h; subst h; simp
  | succ b ih =>
    intro a h
    have h1 := ih (a + 1) (by omega)
    rw [← h1, Nat.factorial_succ, Nat.factorial_succ]
    have hp : ((a + 1 : ℕ) : ZMod p) = -((b + 1 : ℕ) : ZMod p) := by
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
      have : (a + 1) + (b + 1) = p := by omega
      have h2 : ((a + 1 : ℕ) : ZMod p) + ((b + 1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, this, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left h2
    push_cast at hp ⊢
    rw [hp]; ring

end FactRefl

open Nat FactRefl in
theorem OMA.solution : type_of% @OMA.S_mo_215919_c2.main := by
  intro p a hp
  have := Fact.mk hp
  refine ⟨fun h => Nat.mod_eq_zero_of_dvd ((Nat.Prime.dvd_factorial hp).2 h), fun h => ⟨?_, ?_⟩⟩
  · rw [Nat.pos_iff_ne_zero]
    intro h0
    have := (Nat.Prime.dvd_factorial hp).1 (Nat.dvd_of_mod_eq_zero h0)
    omega
  · have hs := split p (p - 1 - a) a (by omega)
    rw [ZMod.wilsons_lemma] at hs
    rcases hp.eq_two_or_odd' with rfl | hodd
    · interval_cases a <;> rfl
    · obtain ⟨k, hk⟩ := hodd
      have hb : p - 1 - a + (a + 1) = 2 * k + 1 := by omega
      have e : ((-1 : ZMod p)) ^ (p - 1 - a) * (-1) ^ (a + 1) = -1 := by
        rw [← pow_add, hb, pow_succ, pow_mul]; simp
      have uu : ((-1 : ZMod p)) ^ (p - 1 - a) * (-1) ^ (p - 1 - a) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; simp
      push_cast
      calc ((a ! : ℕ) : ZMod p) * (((p - 1 - a) ! : ℕ) : ZMod p)
          = (((a ! : ℕ) : ZMod p) * (-1) ^ (p - 1 - a) * (((p - 1 - a) ! : ℕ) : ZMod p)) *
              (-1) ^ (p - 1 - a) := by
            rw [show ((a ! : ℕ) : ZMod p) * (-1) ^ (p - 1 - a) * (((p - 1 - a) ! : ℕ) : ZMod p) *
              (-1) ^ (p - 1 - a) = ((a ! : ℕ) : ZMod p) * (((p - 1 - a) ! : ℕ) : ZMod p) *
              ((-1) ^ (p - 1 - a) * (-1) ^ (p - 1 - a)) by ring, uu, mul_one]
        _ = (-1) ^ (a + 1) := by
            rw [hs]
            calc (-1 : ZMod p) * (-1) ^ (p - 1 - a)
                = (-1) ^ (p - 1 - a) * (-1) ^ (a + 1) * (-1) ^ (p - 1 - a) := by rw [e]
              _ = ((-1) ^ (p - 1 - a) * (-1) ^ (p - 1 - a)) * (-1) ^ (a + 1) := by ring
              _ = (-1) ^ (a + 1) := by rw [uu, one_mul]
