import OMAStatements.S_arxiv_2507_16484_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2507_16484_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_16484_c2.main := by
  intro R _ _ P F p _ self supp tri neg adj proj
  constructor
  · intro symm
    have eq := symm
    rw [star_mul,self] at eq
    refine ⟨F + star F + -(P*F),?_,?_,?_⟩
    · rw [star_add,star_add,star_star,star_neg,symm,add_comm (star F) F]
    · rw [add_mul,add_mul,neg_mul,mul_assoc,supp,eq,add_neg_cancel_right]
    · have h := tri (F + star F) (-(P*F))
      rw [neg] at h
      have b := tri F (star F)
      rw [adj] at b
      linarith [proj F]
  · rintro ⟨E,he,hf,_⟩
    rw [← hf,star_mul,star_mul,self,he,mul_assoc]
