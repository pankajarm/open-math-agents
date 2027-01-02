import OMAStatements.S_mo_319170_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_319170_c2

theorem OMA.solution : type_of% @OMA.S_mo_319170_c2.main := by
  intro m n d G _ φ F Y Z B cl start empty data
  have add {X T U : Betti} (h : exactData d X T U) :
      euler d T = euler d X + euler d U := by
    obtain ⟨a,b,r,h0,hd,seq⟩ := h
    have telescope (k : Nat) (hk : k ≤ d) :
        euler k T = euler k X + euler k U + (-1 : Int)^k * (r k : Int) := by
      induction k with
      | zero => simp [euler, h0]
      | succ i ih =>
        obtain ⟨ho,ht,hx⟩ := seq i hk
        have prev := ih (by omega)
        unfold euler at prev ⊢
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          prev, ho, ht, hx, pow_succ]
        simp only [Nat.cast_add]
        ring
    simpa [hd] using telescope d le_rfl
  have chain (k : Nat) (hk : k ≤ n) :
      euler d (B (F k)) = ∑ i ∈ Finset.range k, euler d (B (Y i \ Z i)) := by
    induction k with
    | zero => simp [start, empty, euler]
    | succ i ih =>
      obtain ⟨_,eq,_,h,_⟩ := data i hk
      rw [add h, eq, ih (by omega), Finset.sum_range_succ]
  refine ⟨?_, chain n le_rfl⟩
  rw [chain n le_rfl, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨_,_,_,_,h,hy,hz⟩ := data i (Finset.mem_range.mp hi)
  rw [map_sub, hy, hz, add h]
  omega
