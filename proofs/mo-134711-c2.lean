import OMAStatements.S_mo_134711_c2
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Finite.Defs

open OMA.S_mo_134711_c2

theorem OMA.solution : type_of% @OMA.S_mo_134711_c2.main := by
  rintro V _ A _ _ cub trans ⟨p,hp,orbit⟩ x y z xy xz yz
  obtain ⟨h,k,n⟩ := hp x
  obtain ⟨w,wu,wv,all⟩ := cub _ _ _ h k n
  have xw := (all w).mpr (Or.inr (Or.inr rfl))
  obtain ⟨e,ex,ew,aut⟩ := trans _ _ _ _ xw xz
  let q := e.symm.trans (p.trans e)
  have Q : ∀ i, q (e i) = e (p i) := by intro i; simp [q]
  have B : ∀ i, q.symm (e i) = e (p.symm i) := by intro i; simp [q]
  have cyc : cycle A q := by
    constructor
    · intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [Q,B]
      obtain ⟨u,v,t⟩ := hp j
      exact ⟨(aut _ _).mp u,(aut _ _).mp v,fun he => t (e.injective he)⟩
    · intro i j
      obtain ⟨s,rfl⟩ := e.surjective i
      obtain ⟨t,rfl⟩ := e.surjective j
      obtain ⟨m,eq⟩ := orbit s t
      have H : ∀ l : Nat, q^[l] (e s) = e (p^[l] s) := by
        intro l
        induction l with
        | zero => rfl
        | succ l ih => rw [Function.iterate_succ_apply',ih,Q,Function.iterate_succ_apply']
      exact ⟨m,(H m).trans (congrArg e eq)⟩
  refine ⟨q,cyc,?_,?_⟩
  · obtain ⟨t,et⟩ := e.surjective y
    have xt := (aut x t).mpr (by rw [ex,et]; exact xy)
    unfold uses
    rw [← et,← ex,Q,B]
    rcases (all t).mp xt with r | r | r
    · exact Or.inl (congrArg e r)
    · exact Or.inr (congrArg e r)
    · exact False.elim (yz (et.symm.trans ((congrArg e r).trans ew)))
  · unfold uses
    rw [← ex,← ew,Q,B]
    rintro (r|r)
    · exact wu (e.injective r)
    · exact wv (e.injective r)
