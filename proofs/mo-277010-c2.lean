import OMAStatements.S_mo_277010_c2
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_277010_c2

private theorem cancelPowers {G : Type} [CommGroup G] (r s : G)
    (a b c d m : Nat) (h : a*d = m + b*c) :
    (r^d / s^b)^a * (s^a / r^c)^b = r^m := by
  rw [div_pow, div_pow, div_mul_div_comm, div_eq_iff_eq_mul]
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    Nat.mul_comm d a, h, Nat.mul_comm b a, Nat.mul_comm c b, pow_add]
  ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_277010_c2.main := by
  intro R _ x y a b c d m _ h roots lift u v
  obtain ⟨r, hr⟩ := roots u
  obtain ⟨s, hs⟩ := roots v
  let α := r^d / s^b
  let β := s^a / r^c
  have first : α^a * β^b = u := (cancelPowers r s a b c d m h).trans hr
  have second : α^c * β^d = v := by
    rw [mul_comm]
    have eq : d*a = m + c*b := by rw [Nat.mul_comm d a, Nat.mul_comm c b, h]
    exact (cancelPowers s r d c b a m eq).trans hs
  obtain ⟨σ,hx,hy⟩ := lift α β
  refine ⟨α, β, first, second, σ, hx, hy, ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    hx, hy, ← first, ← second]
  have coePow (z : Rˣ) (k : Nat) : ((z^k : Rˣ) : R) = (z : R)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Units.val_mul, ih, pow_succ]
  simp only [Units.val_mul, coePow, mul_pow]
  ac_rfl
