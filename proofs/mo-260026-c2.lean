import OMAStatements.S_mo_260026_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_mo_260026_c2

theorem OMA.solution : type_of% @OMA.S_mo_260026_c2.main := by
  intro b hb
  have family (f : Series) : compatible (cw b f) := by
    constructor
    · intro N k h
      exact if_neg (not_le.mpr h)
    · intro M N k hk hm
      simp [cw,hk,hk.trans hm]
  have recovers (f : Series) : recover b (cw b f) = f := by
    funext k
    simp [recover,cw,pow_ne_zero k hb]
  have finite (f : Series) : graded (cw b f) ↔ poly f := by
    constructor
    · rintro ⟨N,hN⟩
      refine ⟨N,?_⟩
      intro k hk
      rw [← recovers f]
      simp [recover,hN k k hk]
    · rintro ⟨N,hN⟩
      exact ⟨N,fun M k hk => by simp [cw,hN k hk]⟩
  refine ⟨fun f => ⟨family f,recovers f,finite f⟩,?_,?_,?_⟩
  · intro f g
    refine ⟨?_,?_,?_⟩
    · funext N k
      by_cases h : k ≤ N <;> simp [cw,h,add_mul]
    · rintro ⟨M,hM⟩ ⟨N,hN⟩
      refine ⟨M+N,?_⟩
      intro k hk
      apply Finset.sum_eq_zero
      intro i _
      by_cases h : M < i
      · rw [hM i h,zero_mul]
      · rw [hN (k-i) (by omega),mul_zero]
    · intro N k
      by_cases h : k ≤ N
      · rw [cw,if_pos h,if_pos h,times,times,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have power : b^k = b^i * b^(k-i) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
        rw [power,cw,cw,if_pos (by omega),if_pos (by omega)]
        ring
      · simp [cw,h]
  · intro a ha
    have right : cw b (recover b a) = a := by
      funext N k
      by_cases h : k ≤ N
      · rw [cw,if_pos h,recover,div_mul_cancel₀ _ (pow_ne_zero _ hb)]
        exact ha.2 k N k le_rfl h
      · rw [cw,if_neg h,ha.1 N k (by omega)]
    refine ⟨right,?_⟩
    constructor
    · intro hg
      refine ⟨recover b a,⟨(finite _).mp (right.symm ▸ hg),right⟩,?_⟩
      rintro f ⟨_,hf⟩
      rw [← hf,recovers]
    · rintro ⟨f,⟨hf,rfl⟩,_⟩
      exact (finite f).mpr hf
  · refine ⟨cw b (fun _ => 1),family _,?_⟩
    intro hg
    obtain ⟨N,hN⟩ := (finite _).mp hg
    exact one_ne_zero (hN (N+1) (by omega))
