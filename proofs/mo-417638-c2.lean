import OMAStatements.S_mo_417638_c2
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_417638_c2

private structure Di where
  f : Bool
  z : ZMod 5
deriving DecidableEq

private def mp (a b : Di) : Di := ⟨a.f ^^ b.f,a.z + if a.f then -b.z else b.z⟩
private def op (a : Di) : Di := ⟨a.f,if a.f then a.z else -a.z⟩

private instance : Group Di where
  mul := mp
  one := ⟨false,0⟩
  inv := op
  mul_assoc := by
    rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩
    change mp (mp _ _) _ = mp _ (mp _ _)
    cases a <;> cases b <;> cases c <;> simp [mp] <;> abel
  one_mul := by
    rintro ⟨a,x⟩
    change mp ⟨false,0⟩ _ = _
    simp [mp]
  mul_one := by
    rintro ⟨a,x⟩
    change mp _ ⟨false,0⟩ = _
    simp [mp]
  inv_mul_cancel := by
    rintro ⟨a,x⟩
    change mp (op _) _ = ⟨false,0⟩
    cases a <;> simp [mp,op]

private def mirrorD : Di := ⟨true,0⟩
private def turn : Di := ⟨false,1⟩


private theorem obs (g : Di) :
    g * bracket mirrorD turn * g⁻¹ ≠ bracket mirrorD (turn^2) ∧
    g * bracket mirrorD turn * g⁻¹ ≠ (bracket mirrorD (turn^2))⁻¹ := by
  have a : bracket mirrorD turn = ⟨false,3⟩ := by decide
  rw [a]
  have E : g * (⟨false,3⟩ : Di) * g⁻¹ =
      if g.f then ⟨false,2⟩ else ⟨false,3⟩ := by
    change mp (mp g _) (op g) = _
    have h : -(3 : ZMod 5) = 2 := by decide
    rcases g with ⟨b,z⟩
    cases b <;> simp [mp,op,h] <;> abel
  rw [E]
  split <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_417638_c2.main := by
  intro k G inst x y h gen pres
  constructor
  · intro H hx hy z
    apply gen H hx _ z
    have hm := H.mul_mem (H.inv_mem (H.pow_mem hy 2)) (H.pow_mem hx 2)
    rw [h, ← pow_mul, show 10*k+5 = (5*k+2)*2+1 by omega, pow_succ,
      inv_mul_cancel_left] at hm
    exact hm
  · intro g
    have h₅ : turn^5 = 1 := by decide
    have h₁ : mirrorD^2 = turn^(10*k+5) := by
      rw [show 10*k+5 = 5*(2*k+1) by omega, pow_mul, h₅, one_pow]
      decide
    have h₂ : turn^(5*k+2) = turn^2 := by rw [pow_add, pow_mul, h₅, one_pow, one_mul]
    obtain ⟨f,hx,hy⟩ := pres Di mirrorD turn h₁
    constructor
    · intro hh
      apply (obs (f g)).1
      simpa only [bracket,map_mul,map_inv,map_pow,hx,hy,h₂] using congrArg f hh
    · intro hh
      apply (obs (f g)).2
      simpa only [bracket,map_mul,map_inv,map_pow,hx,hy,h₂] using congrArg f hh
