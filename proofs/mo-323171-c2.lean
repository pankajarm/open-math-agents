import OMAStatements.S_mo_323171_c2
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Ring

open OMA.S_mo_323171_c2

theorem OMA.solution : type_of% @OMA.S_mo_323171_c2.main := by
  intro R _ t x hx hu
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u
    apply Prod.ext <;> simp only [N] <;> ring
  · intro z
    constructor
    · unfold N
      ring
    apply Prod.ext <;> simp only [N] <;> ring
  · intro z
    simp only [d₁,d₂]
    ring
  · intro r
    simp only [d₃,d₂,Prod.mk.injEq]
    exact ⟨by ring,by ring,by ring⟩
  · rintro ⟨a,b,c⟩
    constructor
    · intro h
      simp only [d₂,Prod.mk.injEq,sub_eq_zero] at h
      have hb : b = t*a := by
        apply hx
        calc
          x*b = b*x := mul_comm _ _
          _ = a*(x*t) := h.2.2.symm
          _ = x*(t*a) := by ring
      have hc : c = t^2*a := by
        apply hx
        calc
          x*c = c*x := mul_comm _ _
          _ = a*(x*t^2) := h.2.1
          _ = x*(t^2*a) := by ring
      exact ⟨a,by rw [hb,hc];rfl⟩
    rintro ⟨r,h⟩
    rw [h]
    simp only [cycle,d₂,Prod.mk.injEq]
    exact ⟨by ring,by ring,by ring⟩
  · intro a b
    simp [cycle,mul_add]
  · intro a b
    constructor
    · rintro ⟨r,h⟩
      exact ⟨r,congrArg Prod.fst h⟩
    rintro ⟨u,hu⟩
    refine ⟨u,?_⟩
    change (x*u,x*t*u,x*t^2*u) = (a-b,t*a-t*b,t^2*a-t^2*b)
    rw [mul_right_comm x t u,mul_right_comm x (t^2) u,hu]
    exact Prod.ext rfl (Prod.ext (by dsimp;ring) (by dsimp;ring))
  rintro ⟨r,h⟩
  exact hu r (congrArg Prod.fst h)
