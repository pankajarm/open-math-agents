import OMAStatements.S_mo_331339_c2
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic

open OMA.S_mo_331339_c2

theorem OMA.solution : type_of% @OMA.S_mo_331339_c2.main := by
  intro R _ N _
  refine ⟨?_,?_,?_,?_⟩
  · rintro a b ⟨ha,hb⟩
    constructor
    · rintro ⟨_,_,eq⟩
      have e := sub_eq_zero.mp eq
      have p : a = point (a 0) := by
        funext i
        by_cases z : i = 0
        · simp [point,z]
        rw [point,if_neg z]
        by_cases k : i < 0
        · exact ha i k
        · exact (congrFun e i).trans (hb i (by omega))
      exact ⟨p,e.symm.trans p⟩
    · rintro ⟨h,k⟩
      have e : ∀ c : R, d (point c) = 0 := by
        intro c
        funext i
        by_cases z : i = 0 <;> simp [d,point,z]
      exact ⟨(congrArg d h).trans (e _),(congrArg d k).trans (e _),
        sub_eq_zero.mpr (h.trans k.symm)⟩
  · intro a b
    funext i
    simp [boundary,d,mul_sub]
  · rintro u v w ⟨hu,hv⟩ hw closed
    refine ⟨?_,?_,⟨?_,?_⟩,?_,?_,?_⟩
    · intro i hi; simp [above,hw i hi]
    · intro i hi; simp [below,hw i hi]
    · intro i hi; simp [above,not_le.mpr hi]
    · intro i hi; simp [below,not_lt.mpr hi.le]
    · funext i
      by_cases e : 0 ≤ i
      · have r : u i - v i - d w i = 0 := congrFun closed i
        rw [hv i e,sub_zero] at r
        simpa [d,above,e] using (sub_eq_zero.mp r).symm
      · simp [d,above,e,hu i (by omega)]
    · funext i
      by_cases e : i < 0
      · have r : u i - v i - d w i = 0 := congrFun closed i
        rw [hu i e.le,zero_sub] at r
        have t := congrArg Neg.neg (sub_eq_zero.mp r)
        simpa [d,below,e] using t.symm
      · simp [d,below,e,hv i (by omega)]
    · funext i
      rcases lt_or_ge i 0 with h | h
      · simp [above,below,h,not_le.mpr h]
      · simp [above,below,h,not_lt.mpr h]
  · intro f hf c
    constructor
    · rintro ⟨u,v,w,⟨hu,hv⟩,_,_,_,e⟩
      simpa [boundary,point,d,hu 0 le_rfl,hv 0 le_rfl] using (congrFun e 0).symm
    · rintro rfl
      refine ⟨fun i => if 0 < i then f i else 0,below f,0,⟨?_,?_⟩,?_,?_,?_,?_⟩
      · intro i hi; simp [not_lt.mpr hi]
      · intro i hi; simp [below,not_lt.mpr hi]
      · intro i hi; simp [hf i hi]
      · intro i hi; simp [below,hf i hi]
      · intro i _; rfl
      · funext i
        rcases lt_trichotomy i 0 with h | h | h
        · simp [boundary,d,point,below,h,h.ne,not_lt.mpr h.le]
        · simp [boundary,d,point,below,h]
        · simp [boundary,d,point,below,h,h.ne',not_lt.mpr h.le]
