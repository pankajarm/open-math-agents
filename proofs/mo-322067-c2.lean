import OMAStatements.S_mo_322067_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_322067_c2

theorem OMA.solution : type_of% @OMA.S_mo_322067_c2.main := by
  intro r hr
  let c := (r : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have diff : c ≠ c⁻¹ := by
    intro e
    have t : c*c = 1 := (congrArg (fun z => c*z) e).trans (mul_inv_cancel₀ hc)
    have p : r*r = 1 := Complex.ofReal_injective (by rw [Complex.ofReal_mul]; exact t.trans Complex.ofReal_one.symm)
    nlinarith
  let A : V → V := fun x => (c*x.1,c⁻¹*x.2)
  let B : V → V := fun x => (-x.2,x.1)
  let U : V → V := fun x => (c⁻¹*x.1,c*x.2)
  let W : V → V := fun x => (x.2,-x.1)
  have p : pair A U := by
    intro x
    simp [A,U,← mul_assoc,mul_inv_cancel₀ hc,inv_mul_cancel₀ hc]
  have q : pair B W := by
    intro x
    simp [B,W]
  refine ⟨A,B,U,W,?_,?_,p,q,?_,?_,?_⟩
  · intro x y a
    constructor
    · apply Prod.ext <;> simp [A] <;> ring
    calc
      area (A x) (A y) = c * c⁻¹ * area x y := by unfold A area; dsimp; ring
      _ = area x y := by rw [mul_inv_cancel₀ hc,one_mul]
  · intro x y a
    constructor
    · apply Prod.ext <;> simp [B] <;> ring
    unfold area B
    dsimp
    ring
  · intro x
    rw [(q _).2,(p _).2,(q _).1,(p _).1]
  · rintro ⟨x,y⟩ a b h g
    have e : c*x = a*x := congrArg Prod.fst h
    have f : c⁻¹*y = a*y := congrArg Prod.snd h
    have l : -y = b*x := congrArg Prod.fst g
    have k : x = b*y := congrArg Prod.snd g
    by_cases hx : x = 0
    · have hy : y = 0 := by simpa [hx] using l
      simp [hx,hy]
    have hy : y ≠ 0 := by intro z; exact hx (by simpa [z] using k)
    exact False.elim (diff ((mul_right_cancel₀ hx e).trans (mul_right_cancel₀ hy f).symm))
  simp [A,c]
