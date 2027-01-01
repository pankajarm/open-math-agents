import OMAStatements.S_mo_496439_c2
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

open OMA.S_mo_496439_c2

theorem OMA.solution : type_of% @OMA.S_mo_496439_c2.main := by
  intro t full d D _ hact hd hD
  have wm : (wild.map moved).sum = 6 := by decide
  have wr : (wild.map regular).sum = 48 := by decide
  have tm : (tameCoset.map moved).sum = 6 := by decide
  have tr : (tameCoset.map regular).sum = 72 := by decide
  unfold numerator at hd hD
  rw [wm,tm] at hd
  rw [wr,tr] at hD
  cases full with
  | false =>
    simp only [inertiaSize, Bool.false_eq_true, if_false] at hd hD
    refine ⟨⟨(fun h => (by cases h)), ?_⟩, (fun h => (by cases h)), fun _ => by omega, by omega⟩
    intro h
    omega
  | true =>
    obtain ⟨u,hu,h⟩ := hact rfl
    have conjugate : s ∘ c ∘ s = c ∘ c := by
      funext i
      revert i
      decide
    rw [conjugate] at h
    have odd : t%2 = 1 := by
      by_contra he
      have ht : t = 2*(t/2) := by omega
      rw [ht, pow_mul, neg_one_sq, one_pow, one_mul] at h
      exact hu h.symm
    simp only [inertiaSize, if_true] at hd hD
    exact ⟨⟨fun _ => by omega, fun _ => rfl⟩, fun _ => ⟨by omega, odd⟩,
      (fun h => (by cases h)), by omega⟩
