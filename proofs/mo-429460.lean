import OMAStatements.S_mo_429460
import Mathlib

namespace OMA_H_S
open Polynomial

theorem ex (K : Type) [Field K] (p a b : ℕ) (h : a + b = p) :
    LinearMap.ker (LinearMap.mulLeft K ((Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ p}) X) ^ a)) =
    LinearMap.range (LinearMap.mulLeft K ((Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ p}) X) ^ b)) := by
  ext y
  simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.mulLeft_apply]
  constructor
  · intro hy
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      ← h, pow_add] at hy
    obtain ⟨g, hg⟩ := (mul_dvd_mul_iff_left (pow_ne_zero a (X_ne_zero (R := K)))).1 hy
    exact ⟨Ideal.Quotient.mk _ g, by rw [hg, map_mul, map_pow]⟩
  · rintro ⟨z, rfl⟩
    rw [← mul_assoc, ← pow_add, h, ← map_pow]
    have : Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ p}) (X ^ p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [this, zero_mul]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_429460.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro q e hq he hc m
    have : NeZero e := ⟨by omega⟩
    have hu : IsUnit (q : ZMod e) := (ZMod.isUnit_iff_coprime q e).2 hc
    refine ⟨(hu.isOfFinOrder).orderOf_pos, ?_⟩
    have h1 : (q : ZMod e) ^ m = 1 := pow_orderOf_eq_one _
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
    push_cast
    rw [h1, sub_self]
  · intro K _ p hp R xbar mulX mulXp
    refine ⟨?_, ?_⟩
    · have := OMA_H_S.ex K p 1 (p-1) (by omega)
      rw [pow_one] at this
      exact this
    · have := OMA_H_S.ex K p (p-1) 1 (by omega)
      rw [pow_one] at this
      exact this
  · intro K G M N _ _ _ _ _ _ ρM ρN f
    refine ⟨fun h g => ?_, fun h g v => ?_⟩
    · rw [LinearMap.mem_ker]
      ext v
      exact sub_eq_zero.2 (h g v)
    · have := LinearMap.congr_fun (LinearMap.mem_ker.1 (h g)) v
      exact sub_eq_zero.1 this
