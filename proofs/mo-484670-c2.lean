import OMAStatements.S_mo_484670_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Int.Basic

open OMA.S_mo_484670_c2

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_484670_c2.main := by
  intro n hn
  have succ (D : ℕ → ℤ) (i : ℕ) :
      prefixSum D (i+1) = prefixSum D i + D i := Finset.sum_range_succ _ _
  have edgeQ (a : ℤ) : prefixSum (edge a) n = 0 ∧ charge n (edge a) = a := by
    have e (i : ℕ) : prefixSum (edge a) i = if 1 = i then a else 0 := by
      simp only [prefixSum, edge, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_range]
      split_ifs <;> omega
    constructor
    · rw [e, if_neg (by omega)]
    · unfold charge
      simp [e, show 1 < n by omega]
  have crit (D : ℕ → ℤ) : fires n D ↔
      prefixSum D n = 0 ∧ (n : ℤ) ∣ charge n D := by
    constructor
    · rintro ⟨f,h0,h1,hD⟩
      have s (i : ℕ) (hi : i ≤ n) :
          prefixSum D i = (f 1-f 0) - (f (i+1)-f i) := by
        induction i with
        | zero => simp [prefixSum]
        | succ i ih =>
          rw [succ, ih (by omega), hD _ (by omega),show i+2 = i+1+1 from rfl]
          omega
      refine ⟨by rw [s n le_rfl,h1,h0,sub_self], f 1-f 0, ?_⟩
      unfold charge
      rw [Finset.sum_congr rfl (fun i hi => s i (Finset.mem_range.mp hi).le),
        Finset.sum_sub_distrib, Finset.sum_range_sub, h0, sub_self, sub_zero,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · rintro ⟨hz,c,hc⟩
      let f : ℕ → ℤ := fun j => ∑ i ∈ Finset.range j, (c - prefixSum D i)
      have d (i : ℕ) : f (i+1) = f i + (c-prefixSum D i) := Finset.sum_range_succ _ _
      have h0 : f n = f 0 := by
        unfold f
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          show (∑ i ∈ Finset.range n, prefixSum D i) = (n : ℤ) * c from hc]
        simp
      refine ⟨f,h0,?_,fun i _ => ?_⟩
      · rw [d n,h0,hz,d 0]
        simp [prefixSum]
      · rw [show i+2 = i+1+1 from rfl,d (i+1), d i, succ]
        omega
  refine ⟨?_,edgeQ,crit,?_⟩
  · intro D E
    simp [charge,prefixSum,Finset.sum_add_distrib]
  · intro G iG v q sur hq
    refine ⟨fun D => sur _,fun x => ⟨edge (v x), edgeQ _⟩, ?_⟩
    intro D x hd hx
    rw [crit, ← hx, and_iff_right hd]
    constructor
    · rintro ⟨a,ha⟩
      refine ⟨a,x-a • q,?_,by simp⟩
      rw [map_sub,map_zsmul,hq,zsmul_eq_mul,Int.cast_id,ha,mul_comm,sub_self]
    · rintro ⟨a,u,hu,rfl⟩
      exact ⟨a,by rw [map_add,map_zsmul,hq,zsmul_eq_mul,Int.cast_id,hu,add_zero,mul_comm]⟩
