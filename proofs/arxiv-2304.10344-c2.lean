import OMAStatements.S_arxiv_2304_10344_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2304_10344_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_10344_c2.main := by
  intro p h l a b d hp hp' hh hl hb ba a1 hd hd' now yes no
  have da : 0 < 1-d*a := by nlinarith
  have db : 0 < 1-d*b := by nlinarith
  have pos := add_pos (mul_pos da hh) (mul_pos db hl)
  rw [div_le_iff₀ pos]
  have cut : (1-d*b)*l ≤ p*((1-d*a)*h+(1-d*b)*l) ↔ d*yes ≤ now := by
    dsimp [yes,now]
    constructor <;> intro e <;> linarith
  rw [cut]
  have y : a*now ≤ yes := by
    have z := mul_nonneg (mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr ba)) hl.le
    dsimp [now,yes]
    linarith
  have tot : yes + no = now := by dsimp [yes,no,now]; ring
  constructor
  · intro u
    exact le_trans (mul_le_mul_of_nonneg_left
      (le_add_of_le_of_nonneg (le_max_left _ _) (le_max_right _ _)) hd) u
  · intro u
    have nn : 0 ≤ now := by
      apply nonneg_of_mul_nonneg_right _ da
      linarith [mul_le_mul_of_nonneg_left y hd]
    rw [max_eq_left ((mul_nonneg (hb.trans ba) nn).trans y)]
    rcases le_total no 0 with hno|hno
    · rwa [max_eq_right hno,add_zero]
    · rw [max_eq_left hno,tot]
      nlinarith
