import OMAStatements.S_mo_158406_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_158406_c2

theorem OMA.solution : type_of% @OMA.S_mo_158406_c2.main := by
  intro K _
  have recover (u : K) : u^3 / u^2 = u := by
    by_cases h : u = 0
    · simp [h]
    rw [div_eq_iff (pow_ne_zero 2 h)]
    ring
  constructor
  · constructor
    · rintro ⟨u,v⟩ ⟨s,t⟩ h
      have e : (u^2,u^3,v) = (s^2,s^3,t) := congrArg Subtype.val h
      obtain ⟨h₁,h₂,h₃⟩ := (show u^2=s^2 ∧ u^3=s^3 ∧ v=t by simpa using e)
      exact Prod.ext ((recover u).symm.trans (by rw [h₁,h₂,recover])) h₃
    · rintro ⟨⟨x,y,z⟩,h⟩
      change x ^ 3 = y ^ 2 at h
      by_cases hx : x = 0
      · rw [hx] at h
        have hy : y = 0 := sq_eq_zero_iff.mp (by simpa using h.symm)
        refine ⟨(0,z),Subtype.ext ?_⟩
        change ((0:K)^2, (0:K)^3,z) = (x,y,z)
        simp [hx,hy]
      have hu : (y/x)^2 = x := by
        rw [div_pow,← h,div_eq_iff (pow_ne_zero 2 hx)]
        ring
      have hv : (y/x)^3 = y := by rw [pow_succ,hu,mul_div_cancel₀ _ hx]
      refine ⟨(y/x,z),Subtype.ext ?_⟩
      change ((y/x)^2, (y/x)^3,z) = (x,y,z)
      rw [hu,hv]
  · have parity (p : Poly K) : ∃ E O : Poly K, ∀ u v : K,
        ev u v p = ev (u^2) v E + u * ev (u^2) v O := by
      induction p with
      | c k => exact ⟨.c k,.c 0,by simp [ev]⟩
      | x => exact ⟨.c 0,.c 1,by simp [ev]⟩
      | y => exact ⟨.y,.c 0,by simp [ev]⟩
      | plus p q ih ik =>
        obtain ⟨a,b,h⟩ := ih
        obtain ⟨c,d,k⟩ := ik
        refine ⟨.plus a c,.plus b d,?_⟩
        intro u v
        simp only [ev,h u v,k u v]
        ring
      | times p q ih ik =>
        obtain ⟨a,b,h⟩ := ih
        obtain ⟨c,d,k⟩ := ik
        refine ⟨.plus (.times a c) (.times .x (.times b d)),
          .plus (.times a d) (.times b c),?_⟩
        intro u v
        simp only [ev,h u v,k u v]
        ring
    intro p
    obtain ⟨E,O,h⟩ := parity p
    refine ⟨E,O,?_⟩
    intro u v x y
    refine ⟨h u v,?_⟩
    rw [h]
    dsimp [x,y]
    generalize ev (u^2) v E = a
    generalize ev (u^2) v O = b
    constructor
    · intro he
      constructor
      · linear_combination u^2*he
      · linear_combination (a-u*b)*he
    · rintro ⟨eq1,eq2⟩
      by_cases hu : u = 0
      · simp [hu] at eq2
        simp [hu,eq2]
      have he : u^2*(a + u*b) = 0 := by linear_combination eq1
      exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hu)
