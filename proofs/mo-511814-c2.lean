import OMAStatements.S_mo_511814_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Hom.Basic

open OMA.S_mo_511814_c2

theorem OMA.solution : type_of% @OMA.S_mo_511814_c2.main := by
  intro G H L K _ _ _ _ p q σ hσ μ ν hm hn
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · intro a f g
    exact hm a (fun x => f (p x)) (fun x => g (p x))
  · intro a f g
    unfold conv
    have h : (fun x : G => ν (fun y => a * f (x*y) + g (x*y))) =
        fun x => a * ν (fun y => f (x*y)) + ν (fun y => g (x*y)) := by
      funext x
      exact hn a (fun y => f (x*y)) (fun y => g (x*y))
    rw [h]
    exact hm a _ _
  · intro a f g
    unfold adj
    simp only [map_add, map_mul]
    rw [hm (σ a) (fun x => σ (f x⁻¹)) (fun x => σ (g x⁻¹))]
    rw [map_add, map_mul, hσ a]
  · funext f
    simp [push]
  · funext f
    simp [push, conv]
  · funext f
    simp [push, adj]
