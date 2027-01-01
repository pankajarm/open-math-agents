import OMAStatements.S_oeis_a019335_c2
import Mathlib.Tactic.Linarith

open OMA.S_oeis_a019335_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a019335_c2.main := by
  intro R _ _ _ e he hu
  have hp : 0 ≤ 1-e := by linarith
  constructor
  · rintro ⟨q,x,y,r,s,hr,hs,hq,hx,hy,hxx,hyy⟩
    have hm := mul_le_mul_of_nonneg_left hq.1 hp
    by_contra h
    have ht := mul_lt_mul_of_pos_right (lt_of_not_ge h) (add_pos hr hs)
    linarith only [hm,hx.1,hy.1,hxx.2,hyy.2,ht]
  · intro hb
    have hm := mul_nonneg he hp
    have hn := mul_nonneg hp (by linarith : 0 ≤ 1-2*e)
    have hq : closeTo e (4*(1-e)) (2*(1+1)) := by
      constructor <;> linarith
    have hx : closeTo e (2*(2*(1-e)^2)) (4*(1-e)) := by
      constructor <;> linarith
    have hr : closeTo e (2*(1-e)^2) 1 := by
      constructor <;> linarith
    exact ⟨4*(1-e),2*(1-e)^2,2*(1-e)^2,1,1,zero_lt_one,zero_lt_one,hq,hx,hx,hr,hr⟩
