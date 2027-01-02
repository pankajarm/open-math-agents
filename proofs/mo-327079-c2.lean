import OMAStatements.S_mo_327079_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Int.Cast.Lemmas

open OMA.S_mo_327079_c2

theorem OMA.solution : type_of% @OMA.S_mo_327079_c2.main := by
  rintro K _ _ a ⟨N,hN⟩
  constructor
  · refine ⟨N - 1, fun n hn => ?_⟩
    rw [derivative, hN (n+1) (by omega), mul_zero]
  intro z
  constructor
  · intro h
    let b (n : ℤ) := if n = 0 then z else a (n-1) / (n : K)
    have hb : Laurent b := by
      refine ⟨min 0 (N+1), fun n hn => ?_⟩
      have hn0 : n ≠ 0 := by omega
      simp only [b, if_neg hn0, hN (n-1) (by omega), zero_div]
    have hb0 : b 0 = z := by simp [b]
    have hd : derivative b = a := by
      funext n
      by_cases he : n + 1 = 0
      · rw [derivative, he, Int.cast_zero, zero_mul]
        exact (show a n = 0 from (congrArg a (show n = -1 by omega)).trans h).symm
      · have hn : ((n+1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr he
        simp only [derivative, b, if_neg he, add_sub_cancel_right, mul_div_cancel₀ _ hn]
    refine ⟨b, ⟨hb,hb0,hd⟩, ?_⟩
    rintro c ⟨_,hc0,hc⟩
    funext n
    by_cases he : n = 0
    · subst n
      exact hc0.trans hb0.symm
    · have e := congrFun (hc.trans hd.symm) (n-1)
      simp only [derivative, sub_add_cancel] at e
      exact mul_left_cancel₀ (Int.cast_ne_zero.mpr he) e
  · rintro ⟨b,⟨_,_,hb⟩,_⟩
    rw [← hb, derivative, neg_add_cancel, Int.cast_zero, zero_mul]
