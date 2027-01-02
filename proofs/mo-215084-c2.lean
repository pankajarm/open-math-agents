import OMAStatements.S_mo_215084_c2
import Mathlib.Tactic.Ring

open OMA.S_mo_215084_c2

private def weight (V : Nat → Int) : Nat → Int
  | 0 => V 0
  | m + 1 => weight V m + 2 * V (m+1)

private theorem expandScaled (V : Nat → Int) (p : Int) (m : Nat) :
    window (scaled V p) m = window (lens p) m - 8*p*weight V m := by
  induction m with
  | zero => simp [window, scaled, weight]
  | succ m ih =>
    simp only [window, weight, ih]
    simp only [scaled, Int.natAbs_neg, Int.natAbs_natCast]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_215084_c2.main := by
  intro V W
  constructor
  · intro eq
    have he : ∀ m, weight V m = weight W m := by
      intro m
      have h := eq m
      unfold oddTotal at h
      rw [expandScaled, expandScaled] at h
      have hn : (8 : Int) * (2 * (m : Int) + 1) ≠ 0 := by omega
      exact mul_left_cancel₀ hn (sub_right_inj.mp h)
    funext m
    cases m with
    | zero => exact he 0
    | succ m =>
      have h := he (m+1)
      rw [weight, weight, he m] at h
      omega
  · intro he
    cases he
    intro m
    rfl
