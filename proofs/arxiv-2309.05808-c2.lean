import OMAStatements.S_arxiv_2309_05808_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2309_05808_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_05808_c2.main := by
  intro s c f normal
  constructor
  · intro x y z w
    have h := normal x y
    have h₁ := sq_nonneg ((c y).1 - (c (f x)).1)
    have h₂ := sq_nonneg ((c y).2 - (c (f x)).2)
    have h₃ := sq_nonneg (z-w)
    unfold OMA.S_arxiv_2309_05808_c2.sq
    refine ⟨by linarith, ?_⟩
    intro eq
    have e₁ : ((c y).1 - (c (f x)).1)^2 = 0 := by linarith
    have e₂ : ((c y).2 - (c (f x)).2)^2 = 0 := by linarith
    have e₃ : (z-w)^2 = 0 := by linarith
    exact ⟨Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp e₁))
      (sub_eq_zero.mp (sq_eq_zero_iff.mp e₂)), (sub_eq_zero.mp (sq_eq_zero_iff.mp e₃)).symm⟩
  constructor
  · intro lines
    refine ⟨f 1 - f 0, f 0, ?_⟩
    intro t
    have h := lines (0,0) (1,1) (t,t) (by simp [line])
    simp only [line, proj] at h
    linarith
  · rintro ⟨a,b,h⟩ p q r hline
    unfold line at hline
    simp only [line, proj, h]
    linarith [congrArg (fun y => a*y) hline]
