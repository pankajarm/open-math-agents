import OMAStatements.S_arxiv_2304_01381_c2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2304_01381_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_01381_c2.main := by
  intro S _ a b c ha hb hc
  refine ⟨?_,?_,?_⟩
  · rintro ⟨u,v,w⟩
    constructor
    · intro eq
      change a*u+b*v+c*w = 0 at eq
      obtain ⟨s,t,hw⟩ := hc w (-u) (-v) (by linear_combination eq)
      rw [hw] at eq
      obtain ⟨r,hr⟩ := hb (v+c*t) (-(u+c*s)) (by linear_combination eq)
      refine ⟨(-t,s,-r),?_⟩
      simp only [skew,Prod.mk.injEq]
      refine ⟨ha _ _ ?_,?_,?_⟩
      · linear_combination eq - b*hr
      · linear_combination hr
      · rw [hw]
        ring
    · rintro ⟨w',h⟩
      rw [h]
      unfold row skew
      dsimp only
      ring
  · rintro ⟨x,y,z⟩
    constructor
    · intro h
      simp only [skew,Prod.mk.injEq,sub_eq_zero] at h
      obtain ⟨t,ht⟩ := hb x y h.2.2.symm
      rw [ht] at h
      refine ⟨t,?_⟩
      simp only [col,Prod.mk.injEq]
      exact ⟨ht,ha _ _ (by linear_combination h.2.2),ha _ _ (by linear_combination -h.2.1)⟩
    · rintro ⟨t,h⟩
      rw [h]
      simp only [skew,col,Prod.mk.injEq]
      constructor
      · ring
      · constructor <;> ring
  · intro t u h
    exact ha _ _ (congrArg Prod.fst h)
