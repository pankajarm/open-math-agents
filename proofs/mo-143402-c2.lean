import OMAStatements.S_mo_143402_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_143402_c2

private theorem combine {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b C : K} (ha : a ≤ C) (hb : b ≤ C) (hc : 0 ≤ C)
    (s t : K) (hs : 0 ≤ s) (ht : 0 ≤ t) (hsum : s+t ≤ 1) :
    a*s+b*t ≤ C := by
  calc
    a*s+b*t ≤ C*s+C*t := add_le_add (mul_le_mul_of_nonneg_right ha hs)
      (mul_le_mul_of_nonneg_right hb ht)
    _ = C*(s+t) := (mul_add _ _ _).symm
    _ ≤ C := by simpa using mul_le_mul_of_nonneg_left hsum hc

theorem OMA.solution : type_of% @OMA.S_mo_143402_c2.main := by
  intro R inst ord strict a b C
  simp only [dual, max_le_iff]
  constructor
  · intro h
    have a1 := h 1 0 (by unfold ball; norm_num)
    have b1 := h 0 1 (by unfold ball; norm_num)
    have d1 := h 1 1 (by unfold ball; norm_num)
    simp only [mul_one, mul_zero, zero_add, add_zero] at a1 b1 d1
    exact ⟨⟨a1.2, by linarith⟩, ⟨b1.2, by linarith⟩, d1.2, by linarith⟩
  · rintro ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hd, hd'⟩
    have hc : 0 ≤ C := by linarith
    have upper (x y : R) (h : ball x y) : a*x+b*y ≤ C := by
      rcases h with ⟨xl,xu,yl,yu,dl,du⟩
      rcases le_total 0 x with hx | hx
      · rcases le_total 0 y with hy | hy
        · rcases le_total y x with hyx | hxy
          · have t := combine ha hd hc (x-y) y (by linarith) hy (by linarith)
            linarith
          · have t := combine hb hd hc (y-x) x (by linarith) hx (by linarith)
            linarith
        · have t := combine ha hb' hc x (-y) hx (by linarith) (by linarith)
          linarith
      · rcases le_total 0 y with hy | hy
        · have t := combine ha' hb hc (-x) y (by linarith) hy (by linarith)
          linarith
        · rcases le_total y x with hyx | hxy
          · have t := combine hb' hd' hc (x-y) (-x) (by linarith) (by linarith) (by linarith)
            linarith
          · have t := combine ha' hd' hc (y-x) (-y) (by linarith) (by linarith) (by linarith)
            linarith
    intro x y h
    refine ⟨?_, upper x y h⟩
    have t := upper (-x) (-y) (by
      rcases h with ⟨xl,xu,yl,yu,dl,du⟩
      unfold ball
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    linarith
