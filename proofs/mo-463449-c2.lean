import OMAStatements.S_mo_463449_c2
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.Ring

open OMA.S_mo_463449_c2

private theorem parity (p : ℤ →+ ZMod 2) (h : Function.Surjective p) (n : ℤ) :
    p n = (n : ZMod 2) := by
  have formula (a : ℤ) : p a = (a : ZMod 2) * p 1 := by
    have e := map_zsmul p a (1 : ℤ)
    simpa only [zsmul_eq_mul,Int.cast_id,mul_one] using e
  obtain ⟨x,hx⟩ := h 1
  have cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases cases (p 1) with e|e
  · rw [formula,e,mul_zero] at hx
    exact (zero_ne_one hx).elim
  rw [formula,e,mul_one]

private theorem coeff (f : ℤ →+ ℤ) (x : ℤ) : f x = x * f 1 := by
  have e := map_zsmul f x (1 : ℤ)
  simpa only [zsmul_eq_mul,Int.cast_id,mul_one] using e

private theorem compute (s : Segment) : computation s := by
  refine ⟨parity _ s.torsExact,?_,?_⟩
  · obtain ⟨x,hx⟩ := s.freeExact 1
    rw [coeff,mul_comm] at hx
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hx with e|e
    · left
      intro n
      rw [coeff,e,mul_one]
    right
    intro n
    rw [coeff,e,mul_neg_one]
  have ev (n : ℤ) : (∃ x, s.other x = n) ↔ Even n := by
    rw [s.otherExact,parity _ s.endExact,ZMod.intCast_eq_zero_iff_even]
  obtain ⟨x,hx⟩ := (ev 2).mpr ⟨1,rfl⟩
  obtain ⟨k,hk⟩ := (ev _).mp ⟨1,rfl⟩
  rw [coeff,hk] at hx
  have h : k*x = 1 := by
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    calc
      2*(k*x) = x*(k+k) := by ring
      _ = 2*1 := by rw [hx,mul_one]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with e|e
  · left
    intro n
    rw [coeff,hk,e]
    ring
  right
  intro n
  rw [coeff,hk,e]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_463449_c2.main := by
  intro O Sp
  refine ⟨compute O,compute Sp,?_,?_,?_⟩
  · apply AddMonoidHom.ext
    intro x
    rw [parity _ Sp.torsExact,parity _ O.torsExact]
  · intro x
    exact ⟨fun _ => O.freeExact x,fun _ => Sp.freeExact x⟩
  intro x
  rw [Sp.otherExact,O.otherExact,parity _ Sp.endExact,parity _ O.endExact]
