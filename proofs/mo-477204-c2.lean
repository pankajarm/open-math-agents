import OMAStatements.S_mo_477204_c2
import Mathlib.Init

open OMA.S_mo_477204_c2

private theorem noLoss {m n : Nat} (hn : 0 < n) :
    den m n = n ↔ Nat.gcd m n = 1 := by
  unfold den
  constructor
  · intro h
    have hm := Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
    rw [h] at hm
    exact Nat.eq_of_mul_eq_mul_left hn (hm.trans (Nat.mul_one n).symm)
  · intro h
    rw [h, Nat.div_one]

theorem OMA.solution : type_of% @OMA.S_mo_477204_c2.main := by
  constructor
  · intro a b c d hb hd hab hcd
    rw [noLoss (Nat.mul_pos hb hd)]
    constructor
    · intro h
      have hr := Nat.gcd_eq_one_iff.mp h
      constructor
      · apply Nat.gcd_eq_one_iff.mpr
        intro k ha hd'
        exact hr k (Nat.dvd_mul_right_of_dvd ha c) (Nat.dvd_mul_left_of_dvd hd' b)
      · apply Nat.gcd_eq_one_iff.mpr
        intro k hc hb'
        exact hr k (Nat.dvd_mul_left_of_dvd hc a) (Nat.dvd_mul_right_of_dvd hb' d)
    · rintro ⟨had, hcb⟩
      have h : Nat.gcd a (b*d) = 1 := by
        rw [Nat.gcd_mul_right_right_of_gcd_eq_one hab, had]
      rw [Nat.gcd_mul_right_left_of_gcd_eq_one h,
        Nat.gcd_mul_right_right_of_gcd_eq_one hcb, hcd]
  · refine ⟨by decide, ?_⟩
    rintro ⟨D, h, h4, h9, h36⟩
    have hh : D 36 = D 4 * D 9 := h 4 9 (by decide)
    rw [h4, h9, h36] at hh
    exact (by decide : den 1 3 ≠ den 1 2 * den 2 3) hh
