import OMAStatements.S_mo_120958_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_120958_c2 Polynomial

namespace Quintic

variable {R : Type} [CommRing R] [Algebra ℚ R] (H : R) (h : H^4 = 0)

lemma natUnit (n : ℕ) (hn : n ≠ 0) : IsUnit (n : R) := by
  have e : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  simpa using (isUnit_iff_ne_zero.mpr e).map (algebraMap ℚ R)

include h in
lemma denom (n : ℕ) : IsUnit ((H+(n:R)+1)^4) := by
  rw [add_assoc, ← Nat.cast_succ]
  exact ((show IsNilpotent H from ⟨4,h⟩).isUnit_add_right_of_commute
    (natUnit _ (Nat.succ_ne_zero n)) (Commute.all _ _)).pow _

include h in
lemma recurrence (d : ℕ) : (H+(d:R)+1)^4 * hyper H (d+1) = box (H+d)*hyper H d := by
  rw [hyper, Finset.prod_range_succ]
  change (H+(d:R)+1)^4 * (hyper H d * (box (H+d) * Ring.inverse ((H+d+1)^4))) = _
  calc
    _ = box (H+d)*hyper H d * ((H+(d:R)+1)^4 * Ring.inverse ((H+(d:R)+1)^4)) := by ring
    _ = _ := by rw [Ring.mul_inverse_cancel _ (denom H h d), mul_one]

lemma inj : Function.Injective (wave H) := by
  intro x y e
  have t := congrArg (Polynomial.eval 0) e
  simp [wave] at t
  have hu : IsUnit (6:R) := by simpa using (natUnit (R := R) 6 (by decide))
  exact hu.mul_right_cancel t

include h in
omit [Algebra ℚ R] in
lemma derivative_wave (d : ℕ) (x : R) :
    theta d (wave H x) = wave H ((H+d)*x) := by
  have hc : (C H : R[X])^4 = 0 := by rw [← map_pow, h, map_zero]
  simp only [theta, wave, derivative_mul, derivative_C, derivative_X,
    derivative_pow, derivative_ofNat, map_mul, map_add]
  norm_num
  rw [map_ofNat,map_ofNat]
  linear_combination -(C x * X^3) * hc

include h in
omit [Algebra ℚ R] in
lemma step_wave (d k : ℕ) (x : R) :
    step d k (wave H x) = wave H ((5*(H+d)+k)*x) := by
  rw [step, derivative_wave H h]
  simp only [wave,map_mul,map_add,map_ofNat]
  ring

include h in
lemma pf (a : ℕ → R) :
    PF (fun d => wave H (a d)) ↔
      ∀ d : ℕ, (H+d+1)^4*a (d+1) = box (H+d)*a d := by
  unfold PF
  simp only [derivative_wave H h, step_wave H h]
  have eq (x : R) : (5:R[X]) * wave H x = wave H (5*x) := by
    simp only [wave, map_mul, map_ofNat]; ring
  have z : (wave H (H*(H*(H*(H*a 0))))) = 0 := by
    rw [show H*(H*(H*(H*a 0))) = H^4 * a 0 by ring, h]
    simp [wave]
  simp only [Nat.cast_zero, add_zero, z, true_and, eq, (inj H).eq_iff, Nat.cast_succ]
  apply forall_congr'
  intro d
  unfold box
  ring_nf

include h in
lemma first : hyper H 1 = 120 + 770*H + 575*H^2 - 1150*H^3 := by
  apply (denom H h 0).mul_left_cancel
  rw [recurrence H h]
  have z : hyper H 0 = 1 := by simp [hyper]
  rw [z, Nat.cast_zero,add_zero]
  unfold box
  linear_combination (1150*H^3 + 4025*H^2 + 3830*H + 1075) * h

include h in
lemma second : 8 * hyper H 2 = 907200 + 6481800*H + 8416350*H^2 - 6596750*H^3 := by
  apply (denom H h 1).mul_left_cancel
  rw [mul_left_comm, recurrence H h, first H h, Nat.cast_one]
  unfold box
  linear_combination (-22153250*H^3 - 113767350*H^2 - 195240600*H - 112033000) * h

end Quintic

open Quintic

theorem OMA.solution : type_of% @OMA.S_mo_120958_c2.main := by
  intro R _ _ H h
  constructor
  · intro a
    rw [pf H h]
    constructor
    · rintro ⟨base,rec⟩
      funext d
      induction d with
      | zero => simp [base,hyper]
      | succ d ih =>
        apply (denom H h d).mul_left_cancel
        rw [rec, recurrence H h, ih]
    · rintro rfl
      exact ⟨by simp [hyper], recurrence H h⟩
  · intro l pt hl hp
    unfold Compare
    rw [first H h, second H h]
    constructor
    · linear_combination 575 * hl - 1150 * hp
    · linear_combination (6044750 + 3542000*H) * hl -
        (10138750 + 7084000*H) * hp + 7084000 * h
