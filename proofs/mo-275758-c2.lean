import OMAStatements.S_mo_275758_c2
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_275758_c2

theorem OMA.solution : type_of% @OMA.S_mo_275758_c2.main := by
  intro K _ n hn
  have self (x y : Fin (n+1) → K) : res n (jac n x) y = res n x (jac n y) := by
    simp [res,jac,ite_mul,mul_ite,Fin.rev_eq_iff]
    ring
  refine ⟨self,?_,?_⟩
  · intro x y
    constructor
    · rintro ⟨z,e⟩ u hu
      have g := self z u
      rw [e,hu] at g
      simpa [res,sub_mul,Finset.sum_sub_distrib,sub_eq_zero] using g
    · intro h
      refine ⟨fun _ => (x (Fin.last n) - y (Fin.last n)) / ((n+1 : ℕ) : K), ?_⟩
      funext i
      by_cases e : i = Fin.last n
      · rw [e]
        simp only [jac, if_true, Pi.sub_apply]
        exact mul_div_cancel₀ _ hn
      · let w : Fin (n+1) → K := fun j => if j.rev = i then 1 else 0
        have hw : jac n w = 0 := by
          funext j
          simp [jac,w,Ne.symm e]
        have t := h w hw
        have eq : x i = y i := by simpa [res,w,mul_ite] using t
        simp [jac,e,eq]
  · intro u v h
    funext i
    have he := h (fun j => if j = i.rev then 1 else 0)
    simpa [res,ite_mul] using he
