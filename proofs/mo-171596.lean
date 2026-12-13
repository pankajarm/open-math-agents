import OMAStatements.S_mo_171596
import Mathlib
-- Credit: @pankajarm

open Polynomial

theorem cohomX_ne_zero :
    (Ideal.Quotient.mk (Ideal.span ({2 * X, X ^ 4} : Set (Polynomial ℤ))) X) ≠ 0 := by
  intro h
  let f : Polynomial ℤ →+* ZMod 4 := Polynomial.eval₂RingHom (Int.castRingHom (ZMod 4)) 2
  have hle : Ideal.span ({2 * X, X ^ 4} : Set (Polynomial ℤ)) ≤ RingHom.ker f := by
    rw [Ideal.span_le]
    intro p hp
    rcases hp with rfl | hp
    · exact RingHom.mem_ker.mpr (by simp [f]; decide)
    · rw [Set.mem_singleton_iff] at hp
      subst hp
      exact RingHom.mem_ker.mpr (by simp [f]; decide)
  have := congrArg (Ideal.Quotient.lift _ f (fun a ha => RingHom.mem_ker.mp (hle ha))) h
  rw [map_zero, Ideal.Quotient.lift_mk] at this
  simp [f] at this
  exact absurd this (by decide)

theorem ktheoryY_four_ne_zero :
    4 * (Ideal.Quotient.mk (Ideal.span ({X ^ 2 + 2 * X, X ^ 4} : Set (Polynomial ℤ))) X) ≠ 0 := by
  intro h0
  have h : Ideal.Quotient.mk (Ideal.span ({X ^ 2 + 2 * X, X ^ 4} : Set (Polynomial ℤ))) (4 * X) = 0 := by
    rw [map_mul, map_ofNat]; exact h0
  let f : Polynomial ℤ →+* ZMod 16 := Polynomial.eval₂RingHom (Int.castRingHom (ZMod 16)) 14
  have hle : Ideal.span ({X ^ 2 + 2 * X, X ^ 4} : Set (Polynomial ℤ)) ≤ RingHom.ker f := by
    rw [Ideal.span_le]
    intro p hp
    rcases hp with rfl | hp
    · exact RingHom.mem_ker.mpr (by simp [f]; decide)
    · rw [Set.mem_singleton_iff] at hp
      subst hp
      exact RingHom.mem_ker.mpr (by simp [f]; decide)
  have := congrArg (Ideal.Quotient.lift _ f (fun a ha => RingHom.mem_ker.mp (hle ha))) h
  rw [map_zero, Ideal.Quotient.lift_mk] at this
  simp [f] at this
  exact absurd this (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_171596.main := by
  intro x y
  have h2 : 2 * x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have h4 : x ^ 4 = 0 := by
    have : Ideal.Quotient.mk _ (X ^ 4) = (0 : OMA.S_mo_171596.CohomRP7) :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    simpa [x] using this
  have hy1 : y ^ 2 + 2 * y = 0 := by
    have : Ideal.Quotient.mk _ (X ^ 2 + 2 * X) = (0 : OMA.S_mo_171596.KTheoryRP7) :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [map_add, map_mul, map_pow, map_ofNat] at this
    exact this
  have hy4 : y ^ 4 = 0 := by
    have : Ideal.Quotient.mk _ (X ^ 4) = (0 : OMA.S_mo_171596.KTheoryRP7) :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    simpa [y] using this
  refine ⟨cohomX_ne_zero, ?_, ?_, hy4, ?_, ktheoryY_four_ne_zero⟩
  · linear_combination (2 + 3 * x + 2 * x ^ 2) * h2 + h4
  · linear_combination hy1
  · linear_combination (y ^ 2 - 2 * y + 4) * hy1 - hy4
