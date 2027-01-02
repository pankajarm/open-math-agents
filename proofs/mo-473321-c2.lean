import OMAStatements.S_mo_473321_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_473321_c2

theorem OMA.solution : type_of% @OMA.S_mo_473321_c2.main := by
  intro U V _ _ _ _
  constructor
  · intro u v hv hu
    let b := variation u v
    have hvu (x : U) : b (u x) = v (u x) := by
      simp [b, variation, hv]
    have huv (y : V) : u (b y) = u (v y) := by
      simp [b, variation, hu]
    have hf : firstArrow u b = -v := by
      ext y
      change -b y + (1/2 : ℂ) • b (u (b y)) = -(v y)
      rw [huv,hvu]
      change -(v y + (1/2 : ℂ) • v (u (v y))) + _ = _
      abel
    have hs : secondArrow u b = variation (-v) u := by
      ext x
      change u x - (1/2 : ℂ) • u (b (u x)) = u x + (1/2 : ℂ) • u (-(v (u x)))
      rw [hvu,map_neg,smul_neg,sub_eq_add_neg]
    refine ⟨hf,hs,fun x => congrArg (x + ·) (hvu x),?_,?_⟩
    · intro y
      change y + secondArrow u b (firstArrow u b y) = _
      rw [hf, hs]
      simp [variation, hu, sub_eq_add_neg]
    · intro y
      rw [huv,map_sub,map_sub,hu]
      abel
  · intro P Q _ _ _ _ a b c d f g h₁ h₂
    constructor
    · intro y
      simp [firstArrow,h₁,h₂]
    · intro x
      simp [secondArrow,h₁,h₂]
