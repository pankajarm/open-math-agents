import OMAStatements.S_mo_197796_c2
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_197796_c2 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_197796_c2.main := by
  intro n
  constructor
  · intro f
    simp only [E,F,H,derivative_mul,derivative_sub,derivative_C,derivative_X,
      map_mul, map_add, map_ofNat, derivative_ofNat]
    refine ⟨?_,?_,?_,?_⟩ <;> ring
  intro i j hi hj
  have divide (T S : ℂ[X] → ℂ[X]) (a : ℂ) (ha : a ≠ 0)
      (h : Generated n T) (e : ∀ f, T f = C a * S f) : Generated n S := by
    have he : (fun f => C a⁻¹ * T f) = S := by
      funext f
      rw [e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
    rw [← he]
    exact Generated.scalar _ h
  have down (k : ℕ) : Generated n (entry k j) → Generated n (entry 0 j) := by
    induction k with
    | zero => exact id
    | succ k ih =>
      intro h
      apply ih
      apply divide _ _ ((k+1 : ℕ) : ℂ) (by exact_mod_cast Nat.succ_ne_zero k) h.lower
      intro f
      simp only [E,entry,derivative_C_mul,derivative_X_pow_succ,Nat.cast_succ]
      ring
  have up (k : ℕ) (h : Generated n (entry k j)) (hk : k < n) :
      Generated n (entry (k+1) j) := by
    apply divide _ _ ((n : ℂ)-k) (sub_ne_zero.mpr (by exact_mod_cast hk.ne')) h.raise
    intro f
    have e : X * derivative (entry k j f) = C (k : ℂ) * entry k j f := by
      cases k with
      | zero => simp [entry]
      | succ k =>
        simp only [entry,derivative_C_mul,derivative_X_pow_succ,Nat.cast_succ]
        rw [pow_succ]
        ring
    rw [F, e, entry, entry, map_sub, pow_succ]
    ring
  induction i with
  | zero => exact down j (Generated.project j hj)
  | succ i ih => exact up i (ih (by omega)) hi
