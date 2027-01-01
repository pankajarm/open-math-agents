import OMAStatements.S_mo_511322_c2
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open OMA.S_mo_511322_c2

private theorem baseDistance (x : ℝ) (hx : 0 ≤ x) (hy : 2*x ≤ 1) (z : ℤ) :
    (x-0)^2 ≤ (x-z)^2 ∧ (2*x < 1 → z ≠ 0 → (x-0)^2 < (x-z)^2) := by
  by_cases h : z = 0
  · subst z
    simp
  rcases lt_or_gt_of_ne h with hneg | hpos
  · have hz : (z : ℝ) < 0 := by exact_mod_cast hneg
    have h1 : (x-0)^2 < (x-z)^2 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hx hz.le]
    exact ⟨h1.le, fun _ _ => h1⟩
  · have hz : 1 ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ (z : ℝ)-2*x by linarith) (show 0 ≤ (z : ℝ) by linarith)]
    · intro hlt _
      nlinarith [mul_pos (show 0 < (z : ℝ)-2*x by linarith) (show 0 < (z : ℝ) by linarith)]

theorem OMA.solution : type_of% @OMA.S_mo_511322_c2.main := by
  classical
  intro I inst w q hw hq
  constructor
  · intro h i
    obtain ⟨m, hm, hv⟩ := h (fun j => if i = j then 1 else 0)
    simp [mul_ite, ite_mul, Finset.sum_ite_eq] at hv
    obtain ⟨hx, hy⟩ := hq i
    rcases hy.eq_or_lt with he | lt
    · exact Or.inr he
    have hm0 : m i = 0 := by
      by_contra hne
      have hle := hm i 0
      rw [Int.cast_zero] at hle
      exact (baseDistance _ hx hy _).2 lt hne |>.not_ge hle
    rw [hm0, Int.cast_zero, sub_zero] at hv
    exact Or.inl (le_antisymm (nonpos_of_mul_nonpos_right hv (hw i)) hx)
  intro h v
  let m : I → ℤ := fun i => if 0 < v i ∧ 2*q i = 1 then 1 else 0
  refine ⟨m, ?_, Finset.sum_nonpos ?_⟩
  · intro i z
    have he := (baseDistance _ (hq i).1 (hq i).2 z).1
    dsimp [m]
    split
    · rename_i hi
      rw [Int.cast_one]
      nlinarith [hi.2]
    · rwa [Int.cast_zero]
  intro i _
  dsimp [m]
  split
  · rename_i hi
    rw [Int.cast_one]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (hw i) hi.1).le (by linarith [hi.2])
  · rename_i hi
    rw [Int.cast_zero, sub_zero]
    rcases h i with h0 | he
    · simp [h0]
    have hn : v i ≤ 0 := le_of_not_gt (fun e => hi ⟨e, he⟩)
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hw i).le hn) (hq i).1
