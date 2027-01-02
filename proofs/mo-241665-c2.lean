import OMAStatements.S_mo_241665_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_241665_c2

theorem OMA.solution : type_of% @OMA.S_mo_241665_c2.main := by
  intro t s h
  have nz : t-s ≠ 0 := sub_ne_zero.mpr h
  have fib : ∀ z z', coord t z = coord t z' ↔ ∃ w, z - z' = bar t w := by
    rintro ⟨x,y⟩ ⟨a,b⟩
    change y - t*x = b - t*a ↔ ∃ w : Triple, (x-a,y-b) = (w.2.2,t*w.2.2)
    constructor
    · intro e
      refine ⟨(0,0,x-a),Prod.ext rfl ?_⟩
      change y-b = t*(x-a)
      linear_combination e
    · rintro ⟨⟨_,_,c⟩,e⟩
      have e₁ : x-a = c := congrArg Prod.fst e
      have e₂ : y-b = t*c := congrArg Prod.snd e
      linear_combination e₂ - t*e₁
  refine ⟨?_,?_,?_,?_,fib,?_⟩
  · rintro ⟨a,b⟩ ⟨x,y⟩ e
    have e₁ : a+b = x+y := congrArg Prod.fst e
    have e₂ : t*a+s*b = t*x+s*y := congrArg (fun q => q.2.1) e
    have ax : a = x := by
      apply mul_left_cancel₀ nz
      linear_combination e₂ - s*e₁
    subst x
    exact Prod.ext rfl (add_left_cancel e₁)
  · rintro ⟨a,b,c⟩
    constructor
    · intro h0
      have hc : c = 0 := congrArg (fun q => q.2.1) h0
      subst c
      let r := (b-s*a)/(t-s)
      have e : (t-s)*r = b-s*a := mul_div_cancel₀ _ nz
      refine ⟨(r,a-r),?_⟩
      change (r+(a-r), t*r+s*(a-r), (0:ℂ)) = (a,b,0)
      exact Prod.ext (show r+(a-r) = a by ring)
        (Prod.ext (show t*r+s*(a-r) = b by linear_combination e) rfl)
    · rintro ⟨z,hz⟩
      rw [← hz]
      simp [dOne,dTwo,Prod.mk_zero_zero]
  · rintro a ⟨x,y⟩ ⟨u,v⟩
    change a*y+v-t*(a*x+u) = a*(y-t*x)+(v-t*u)
    ring
  · intro c
    exact ⟨(0,c), by simp [coord]⟩
  · intro z
    refine ⟨coord t z, (fib _ _).mp (by simp [coord]), ?_⟩
    intro c h'
    simpa [coord] using ((fib _ _).mpr h').symm
