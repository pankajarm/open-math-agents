import OMAStatements.S_arxiv_2410_21057_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2410_21057_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_21057_c2.main := by
  intro F _ a b c d u v s t
  have classify : adhm a b c d u v s t ↔ s = 0 ∧ t = 0 ∧ d = a*u ∧ v = c+b*u := by
    constructor
    · intro h
      have e := h (1,0)
      have f := h (0,1)
      simp [X,Y] at e f
      have hv : v = c+b*u := e.2.symm
      have hd : d = a*u := by
        calc
          d = (d+b*v)-v*b := by ring
          _ = (u*a+v*b)-v*b := by rw [f.2]
          _ = a*u := by ring
      have hs : s = 0 := by
        have l := e.1
        rw [hd] at l
        exact add_left_cancel (l.trans (add_zero _).symm)
      have ht : t = 0 := by
        have l := f.1
        rw [hd,hv] at l
        apply add_left_cancel (a := a*(c+b*u))
        rw [l]
        ring
      exact ⟨hs,ht,hd,hv⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩ p
      dsimp [X,Y]
      constructor <;> ring
  refine ⟨classify,?_,?_,?_,?_⟩
  · intro p q r
    apply Prod.ext <;> dsimp [product] <;> ring
  · intro p q
    apply Prod.ext <;> dsimp [product] <;> ring
  · intro p
    simp [product,X]
  · intro h p
    obtain ⟨_,_,hd,hv⟩ := classify.mp h
    rw [hd,hv]
    apply Prod.ext <;> dsimp [product,Y] <;> ring
