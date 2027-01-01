import OMAStatements.S_mo_509165_c2
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_509165_c2

variable {K : Type} [Field K]

private theorem eliminate (r y : K) :
    A y ^ 2 * cubic r = link r y * ((r-9)*A y-y) + (r*den y-num y) := by
  simp only [A,cubic,link,den,num]
  ring

set_option maxHeartbeats 1200000 in
private theorem resultant (y : K) :
    A y * (num y)^2 + y * num y * den y - (y^4+y^3)*(den y)^2 =
      -(A y ^ 2 * poly y) := by
  unfold A num den poly
  ring

private theorem substitute (r y : K) (h : r*den y = num y) :
    (den y)^2 * link r y = -(A y ^ 2 * poly y) := by
  rw [← resultant,← h]
  unfold link
  ring

theorem OMA.solution : type_of% @OMA.S_mo_509165_c2.main := by
  intro K inst r y ha hd
  have ha2 : A y ^ 2 ≠ 0 := pow_ne_zero _ ha
  have hd2 : den y ^ 2 ≠ 0 := pow_ne_zero _ hd
  have he := eliminate r y
  rw [eq_div_iff hd]
  constructor
  · rintro ⟨hc,hq⟩
    rw [hc,hq,mul_zero,zero_mul,zero_add] at he
    have hr := sub_eq_zero.mp he.symm
    have hp := substitute r y hr
    rw [hq,mul_zero,eq_comm,neg_eq_zero] at hp
    exact ⟨(mul_eq_zero.mp hp).resolve_left ha2,hr⟩
  · rintro ⟨hp,hr⟩
    have hx := substitute r y hr
    rw [hp,mul_zero,neg_zero] at hx
    have hq := (mul_eq_zero.mp hx).resolve_left hd2
    rw [hq,zero_mul,hr,sub_self,zero_add] at he
    exact ⟨(mul_eq_zero.mp he).resolve_left ha2,hq⟩
