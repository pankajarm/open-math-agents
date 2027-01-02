import OMAStatements.S_mo_264483_c2
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.BigOperators

open OMA.S_mo_264483_c2

theorem OMA.solution : type_of% @OMA.S_mo_264483_c2.main := by
  intro G K V _ _ _ _ _ ρ B hcard inv nd
  let trace : V → V := fun y => ∑ g : G, ρ g y
  have fixedTrace (y : V) : Fixed ρ (trace y) := by
    intro g
    unfold trace
    rw [map_sum]
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro h
    change ρ g (ρ h y) = ρ (g * h) y
    rw [map_mul]
    rfl
  have detect (x : V) (hx : Fixed ρ x) (y : V) (h : B x (trace y) = 0) :
      B x y = 0 := by
    have same (g : G) : B x (ρ g y) = B x y := by
      have e := inv g x y
      rw [hx g] at e
      exact e
    unfold trace at h
    rw [map_sum] at h
    have prod : (Fintype.card G : K) * B x y = 0 := by
      simpa only [same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h
    exact (mul_eq_zero.mp prod).resolve_left hcard
  constructor
  · intro x hx h
    exact nd x (fun y => detect x hx y (h _ (fixedTrace y)))
  · intro L stable lag x hx
    constructor
    · exact fun h y hy _ => (lag x).mp h y hy
    · intro h
      apply (lag x).mpr
      intro y hy
      have ht : trace y ∈ L := L.sum_mem fun g _ => stable g y hy
      exact detect x hx y (h _ ht (fixedTrace y))
