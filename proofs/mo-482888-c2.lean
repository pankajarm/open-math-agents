import OMAStatements.S_mo_482888_c2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_482888_c2
namespace Seven
set_option maxHeartbeats 1000000 in
theorem coeffs (A B a c b d : ℂ)
    (h : ∀ x : ℂ, quintic A B a (x+c) = x^5 + b*x + d) :
    5*c+(a-A) = 0 ∧ 10*c^2 + 4*c*(a-A) + a*(a-A) = 0 ∧
    10*c^3+6*c^2*(a-A)+3*c*a*(a-A)+a^2*(a-A)+5 = 0 := by
  unfold quintic at h
  have hm := h (-2)
  have hn := h (-1)
  have hz := h 0
  have hp := h 1
  have hq := h 2
  refine ⟨?_,?_,?_⟩
  · linear_combination (hm - 4*hn + 6*hz - 4*hp + hq)/24
  · linear_combination (-hm + 2*hn - 2*hp + hq)/12
  · linear_combination (-hm + 16*hn - 30*hz + 16*hp - hq)/24
end Seven

theorem OMA.solution : type_of% @OMA.S_mo_482888_c2.main := by
  intro A B a h f
  unfold F at f
  constructor
  · intro r
    unfold F quintic
    linear_combination f
  rintro ⟨c,b,d,hq⟩
  obtain ⟨u,v,w⟩ := Seven.coeffs A B a c b d hq
  have e : A = a + 5*c := by linear_combination -u
  subst A
  have hv : c * (a + 2*c) = 0 := by linear_combination -v/5
  rcases mul_eq_zero.mp hv with hc | ha
  · subst c
    ring_nf at w
    norm_num at w
  have ea : a = -2*c := by linear_combination ha
  subst a
  have cube : 2*c^3 - 1 = 0 := by linear_combination -w/5
  have lin : 19 + 2*B*c = 0 := by linear_combination f - (80*c^3+20)*cube
  have quad : 6*c^2 + 21*c - 19 = 0 := by
    linear_combination ((3*c-5)*lin - 2*c*h)/5
  have contra : (1 : ℂ) = 0 := by
    linear_combination ((-3330*c-14157)*cube + (1110*c^2+834*c+596)*quad)/2833
  exact one_ne_zero contra
