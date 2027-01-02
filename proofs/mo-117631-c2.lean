import OMAStatements.S_mo_117631_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_117631_c2

namespace SquareKummer

private theorem desc (f : V → V) (inv : Function.Involutive f)
    (per : ∀ z, period (f z) ↔ period z)
    (lin : ∀ z u (t : ℂ), f (z + t • u) = f z + t • f u) : lifts f := by
  have add (x y : V) : f (x + y) = f x + f y := by simpa using lin x y 1
  have sub (x y : V) : f (x - y) = f x - f y := by
    simpa [sub_eq_add_neg] using lin x y (-1)
  have zero : f 0 = 0 := by simpa using sub 0 0
  have scale (t : ℂ) (x : V) : f (t • x) = t • f x := by simpa [zero] using lin 0 x t
  have H (a : Rep) : admissible (f a.val.1) (f a.val.2) := by
    have z (x : V) : f x = 0 ↔ x = 0 := by simpa only [zero] using (inv.injective.eq_iff (b := 0) (a := x))
    unfold admissible regular
    rw [← add, per, z]
    exact a.property
  let A : Rep → Rep := fun a => ⟨(f a.val.1, f a.val.2), H a⟩
  have pass (a b : Rep) (h : same a b) : Quot.mk same (A a) = Quot.mk same (A b) := by
    apply Quot.sound
    obtain ⟨hab,t,ht,he⟩ := h
    refine ⟨?_,t,ht,?_⟩
    · change period (f a.val.1 - f b.val.1) ∨ period (f a.val.1 + f b.val.1)
      rw [← sub, ← add, per, per]
      exact hab
    · change f a.val.2 = t • f b.val.2
      rw [he,scale]
  let F : Kummer → Kummer := Quot.lift (fun a => Quot.mk same (A a)) pass
  refine ⟨F,H,?_,fun _ => rfl⟩
  intro x
  induction x using Quot.inductionOn with
  | h a =>
    change Quot.mk same (A (A a)) = Quot.mk same a
    apply congrArg (Quot.mk same)
    apply Subtype.ext
    exact Prod.ext (inv _) (inv _)

private theorem perIff (f : V → V) (inv : Function.Involutive f)
    (forward : ∀ z, period z → period (f z)) (z : V) : period (f z) ↔ period z :=
  ⟨fun h => (inv z) ▸ forward (f z) h, forward z⟩

private theorem first (m : ℕ) : anti (top m) := by
  have inv : Function.Involutive (top m) := by
    intro z
    simp [top]
  have per : ∀ z, period (top m z) ↔ period z := by
    apply perIff _ inv
    rintro z ⟨⟨a,b,ha⟩,⟨c,d,hc⟩⟩
    refine ⟨⟨a + 3*m*c,b + 3*m*d,?_⟩,⟨-c,-d,?_⟩⟩
    · simp only [top,ha,hc,nsmul_eq_mul]
      push_cast
      ring
    · simp only [top,hc]
      push_cast
      ring
  have lin : ∀ z u (t : ℂ), top m (z + t • u) = top m z + t • top m u := by
    intro z u t
    apply Prod.ext <;> simp [top,nsmul_eq_mul] <;> ring
  refine ⟨inv,per,lin,?_,Or.inl ?_,desc _ inv per lin⟩
  · intro u v
    simp only [top,nsmul_eq_mul]
    ring
  · refine ⟨⟨0,0,?_⟩,⟨0,0,?_⟩⟩ <;> simp [top,point]

private theorem second (m : ℕ) : anti (bottom m) := by
  have inv : Function.Involutive (bottom m) := by
    intro z
    simp [bottom]
  have per : ∀ z, period (bottom m z) ↔ period z := by
    apply perIff _ inv
    rintro z ⟨⟨a,b,ha⟩,⟨c,d,hc⟩⟩
    refine ⟨⟨a,b,ha⟩,⟨3*m*a-c,3*m*b-d,?_⟩⟩
    simp only [bottom,ha,hc,nsmul_eq_mul]
    push_cast
    ring
  have lin : ∀ z u (t : ℂ), bottom m (z + t • u) = bottom m z + t • bottom m u := by
    intro z u t
    apply Prod.ext <;> simp [bottom,nsmul_eq_mul] <;> ring
  refine ⟨inv,per,lin,?_,Or.inl ?_,desc _ inv per lin⟩
  · intro u v
    simp only [bottom,nsmul_eq_mul]
    ring
  · refine ⟨⟨0,0,by simp [bottom, point]⟩,⟨m,0,?_⟩⟩
    simp [bottom,point,nsmul_eq_mul]
    ring

private theorem free : regular point := by
  rintro ⟨⟨a,b,h⟩,_⟩
  have e := congrArg Complex.re h
  norm_num [point] at e
  have hh : (3:ℝ) * a = 2 := by linarith
  have : (3:ℤ) * a = 2 := by exact_mod_cast hh
  omega

end SquareKummer

open SquareKummer in
theorem OMA.solution : type_of% @OMA.S_mo_117631_c2.main := by
  refine ⟨free, fun m hm => ⟨first m,second m,?_⟩⟩
  rintro g hpos ⟨ha,hb⟩
  let u : V := (1,0)
  let v : V := (0,1)
  have a := ha u v
  have b := hb u v
  have au : top m u = u := by simp [top,u]
  have av : top m v = (3*m) • u - v := by simp [top,u,v]
  have bu : bottom m u = u + (3*m) • v := by simp [bottom,u,v]
  have bv : bottom m v = -v := by simp [bottom,v]
  rw [au,av,map_sub,map_nsmul,nsmul_eq_mul] at a
  rw [bu,bv,map_neg,map_add,AddMonoidHom.add_apply,map_nsmul,AddMonoidHom.nsmul_apply,
    nsmul_eq_mul] at b
  have pu := hpos u (by simp [u])
  have pv := hpos v (by simp [v])
  have pp : (0:ℝ) < ((3*m:ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 3) hm
  linarith [mul_pos pp pu,mul_pos pp pv]
