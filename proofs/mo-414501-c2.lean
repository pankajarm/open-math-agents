import OMAStatements.S_mo_414501_c2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_414501_c2

namespace LocalConverse414501

variable {K : Type} [Field K]

private theorem pair (roots : ∀ z : K, ∃ w : K, w^2 = z) {b c : K} (h : b*c = 1) :
    ∃ u v, u*v = 1 ∧ b = u^2 ∧ c = v^2 := by
  obtain ⟨u, hu⟩ := roots b
  rw [← hu] at h
  refine ⟨u, u*c, ?_, hu.symm, ?_⟩
  · linear_combination h
  · linear_combination -c * h

private theorem coeff {a b c u v : K} (h : liftPair a b c u v) :
    a*b*c = 1 ∧ a+b+c = a*b+b*c+c*a ∧ (u+v)^2 = a+b+c+1 := by
  obtain ⟨hu, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h
  all_goals
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (u*v+1) * hu
    · linear_combination -(u*v+1) * hu
    · linear_combination 2 * hu

end LocalConverse414501

open LocalConverse414501

theorem OMA.solution : type_of% @OMA.S_mo_414501_c2.main := by
  intro K _ roots a b c
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hd, hs⟩
    have he : (a-1)*(b-1)*(c-1) = 0 := by linear_combination hd + hs
    rcases mul_eq_zero.mp he with h | h
    · rcases mul_eq_zero.mp h with h | h
      · have ha := sub_eq_zero.mp h
        rw [ha, one_mul] at hd
        obtain ⟨u,v,hu,hb,hc⟩ := pair roots hd
        exact ⟨u,v,hu,Or.inl ⟨ha,hb,hc⟩⟩
      · have hb := sub_eq_zero.mp h
        rw [hb, mul_one] at hd
        obtain ⟨u,v,hu,ha,hc⟩ := pair roots hd
        exact ⟨u,v,hu,Or.inr (Or.inl ⟨hb,ha,hc⟩)⟩
    · have hc := sub_eq_zero.mp h
      rw [hc, mul_one] at hd
      obtain ⟨u,v,hu,ha,hb⟩ := pair roots hd
      exact ⟨u,v,hu,Or.inr (Or.inr ⟨hc,ha,hb⟩)⟩
  · rintro ⟨u,v,h⟩
    exact ⟨(coeff h).1, (coeff h).2.1⟩
  · intro u v x y hu hx
    have he : (u+v - (x+y))*(u+v + (x+y)) = 0 := by
      linear_combination (coeff hu).2.2 - (coeff hx).2.2
    exact (mul_eq_zero.mp he).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
