import OMAStatements.S_arxiv_1806_04240_c2
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Ring

open OMA.S_arxiv_1806_04240_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_04240_c2.main := by
  intro R _ K _ p L Q e u j r hp unit fac cong
  have detect (k : K) (n : Nat) : p^(e k+1) ∣ L k n ↔ p ∣ Q k n := by
    rw [fac, pow_succ]
    obtain ⟨v,hv⟩ := unit k
    constructor
    · rintro ⟨t,ht⟩
      refine ⟨t*v,?_⟩
      apply mul_left_cancel₀ (pow_ne_zero (e k) hp)
      calc
        _ = p^(e k)*u k*Q k n*v := by
          conv => lhs; rw [← mul_one (Q k n), ← hv]
          ring
        _ = _ := by rw [ht];ring
    · rintro ⟨t,ht⟩
      exact ⟨u k*t,by rw [ht];ring⟩
  have agree (k : K) (n : Nat) : p^(e k+1) ∣ L k n ↔ p^(e j+1) ∣ L j n := by
    rw [detect, detect]
    obtain ⟨v,hv⟩ := cong k n
    have eq := sub_eq_iff_eq_add.mp hv
    constructor
    · rintro ⟨t,ht⟩
      refine ⟨t-v,?_⟩
      rw [mul_sub, ← ht, ← hv]
      ring
    · rintro ⟨t,ht⟩
      exact ⟨v+t,by rw [eq,ht,mul_add]⟩
  refine ⟨fun base k => ⟨?_,fun h => base.2.1 ((agree k r).mp h),
    fun n hn => (agree k n).mpr (base.2.2 n hn)⟩, fun all => all j⟩
  intro n
  exact ⟨u k*Q k n,by rw [fac,mul_assoc]⟩
