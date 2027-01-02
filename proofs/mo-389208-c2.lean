import OMAStatements.S_mo_389208_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_389208_c2

theorem OMA.solution : type_of% @OMA.S_mo_389208_c2.main := by
  intro K fld hp v h1 mul sub bound x y b xn hx hy hb
  let z := y-b
  have factor : z*(z-1)*(z+1) = (y^3-y) - (b^3-b) := by
    calc
      _ = (y^3-y) - (b^3-b) - 3*y*b*z := by unfold z; ring
      _ = _ := by rw [hp,zero_mul,zero_mul,zero_mul,sub_zero]
  have prod : z*(z-1)*(z+1)*(x^2-1) = x^2 := by
    rw [factor,hb,sub_mul,hy]
    ring
  have sq : v (x^2) = 2 := by
    rw [pow_two,mul x x xn xn,hx]
    rfl
  have x2 := pow_ne_zero 2 xn
  have q : v (x^2-1) = 0 := by
    rw [sub _ _ x2 one_ne_zero (by omega),sq,h1]; rfl
  have nn : z*(z-1)*(z+1)*(x^2-1) ≠ 0 := prod.symm ▸ x2
  obtain ⟨n3,nq⟩ := mul_ne_zero_iff.mp nn
  obtain ⟨n2,np⟩ := mul_ne_zero_iff.mp n3
  obtain ⟨nz,nm⟩ := mul_ne_zero_iff.mp n2
  have total := congrArg v prod
  rw [mul _ _ n3 nq,mul _ _ n2 np,mul _ _ nz nm,q,sq] at total
  have gap (s t : K) (hs : s ≠ 0) (ht : t ≠ 0) (h : s-t = 1) :
      min (v s) (v t) ≤ 0 ∧ (v s = v t ∨ min (v s) (v t) = 0) := by
    refine ⟨?_,?_⟩
    · have ht' := bound s t hs ht (by rw [h]; exact one_ne_zero)
      rwa [h,h1] at ht'
    by_cases e : v s = v t
    · exact Or.inl e
    · exact Or.inr (by rw [← sub s t hs ht e,h,h1])
  have g₁ := gap z (z-1) nz nm (by ring)
  have g₂ := gap (z+1) z np nz (by ring)
  have g₃ := gap (z-1) (z+1) nm np (by
    calc
      (z-1) - (z+1) = (1:K) - 3 := by ring
      _ = 1 := by rw [hp,sub_zero])
  change orders (v z) (v (z-1)) (v (z+1))
  unfold orders
  omega
