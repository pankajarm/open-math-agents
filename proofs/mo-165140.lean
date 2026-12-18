import OMAStatements.S_mo_165140
import Mathlib
-- Credit: @pankajarm

namespace OMA.X237w1P165140
open OMA.S_mo_165140

theorem sign_xor (a b : Bool) : sign (xor a b) = sign a * sign b := by
  cases a <;> cases b <;> rfl

theorem lp_eq {V : Type} (D : Data V) (c : Loop V) :
    localProduct D c = sign (xor (parity (opposing D) c) (parity (leaves D) c)) := by
  induction c with
  | nil => rfl
  | cons a t ih =>
    simp only [localProduct, parity, ih, sign_xor]
    ring

theorem q_eq {V : Type} (D : Data V) (c : Loop V) :
    q D c = !(xor (parity (opposing D) c) (parity (leaves D) c)) := by
  simp [q]

end OMA.X237w1P165140

open OMA.S_mo_165140 in
theorem OMA.solution : type_of% @OMA.S_mo_165140.main := by
  intro V D cycles
  induction cycles with
  | nil => simp [stateSum, arf, sign]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    simp only [stateSum, arf, OMA.X237w1P165140.lp_eq, OMA.X237w1P165140.q_eq, ih,
      List.length_cons, pow_succ]
    generalize xor (parity (opposing D) a) (parity (leaves D) a) = x
    generalize xor (parity (opposing D) b) (parity (leaves D) b) = y
    rw [OMA.X237w1P165140.sign_xor]
    generalize sign (arf D t) = s
    generalize (2:Int) ^ t.length = m
    cases x <;> cases y <;> simp [sign] <;> ring
