import OMAStatements.S_mo_53362_c2
import Mathlib.Algebra.Field.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.Equiv

open OMA.S_mo_53362_c2

theorem OMA.solution : type_of% @OMA.S_mo_53362_c2.main := by
  intro K _ _ i hi
  have hu : u i ≠ 0 := by
    intro h
    unfold u at h
    have he : i = 0 := by linear_combination 3/4*h
    rw [he] at hi
    norm_num at hi
  have hu1 : u i ≠ 1 := by
    intro h
    unfold u at h
    have he : i = 3/4 := by linear_combination 3/4*h
    rw [he] at hi
    norm_num at hi
  have h0 : P i (r i) ≠ 0 := by
    have h1 : r i ≠ 0 := by
      intro h
      unfold r at h
      have he : i = -1 := by linear_combination 3*h
      rw [he] at hi
      norm_num at hi
    have h2 : r i ≠ 1 := by
      intro h
      unfold r at h
      have he : i = 2 := by linear_combination 3*h
      rw [he] at hi
      norm_num at hi
    have h3 : r i ≠ u i := by
      intro h
      unfold r u at h
      have he : i = 1/3 := by linear_combination -h
      rw [he] at hi
      norm_num at hi
    exact mul_ne_zero (mul_ne_zero h1 (pow_ne_zero 2 (sub_ne_zero.mpr h2)))
      (pow_ne_zero 3 (sub_ne_zero.mpr h3))
  have hd (z : K) : DP i z = 6*(z-1)*(z-u i)^2*(z-r i)^2 := by
    unfold DP r u
    linear_combination -(2/3)*(z-1)*(z-4*i/3)^2*hi
  refine ⟨hu, hu1, h0, hd, ?_, ?_⟩
  · intro z hz
    rw [hd] at hz
    by_cases h1 : z = 1
    · exact Or.inl (by simp [B, P, h1])
    by_cases h2 : z = u i
    · exact Or.inl (by simp [B, P, h2])
    by_cases h3 : z = r i
    · exact Or.inr (by rw [h3]; exact div_self h0)
    exact False.elim (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num : (6:K) ≠ 0) (sub_ne_zero.mpr h1))
        (pow_ne_zero 2 (sub_ne_zero.mpr h2))) (pow_ne_zero 2 (sub_ne_zero.mpr h3)) hz)
  intro σ
  refine ⟨fun z => by simp [B, P, u, r, map_ofNat], ?_⟩
  constructor
  · rintro ⟨a,b,_,_,hb⟩
    have hb0 := (hb 0 1).mp (by simp [black])
    have hb1 := (hb 1 2).mp (by simp [black])
    have hu' := (hb (u i) 3).mp (by simp [black])
    simp [black] at hb0
    simp [black, hb0] at hb1
    simp [black, hb0, hb1] at hu'
    unfold u at hu'
    linear_combination -3/4*hu'
  · intro hσ
    rw [hσ]
    exact ⟨1,0,one_ne_zero,fun z => by simp,fun z n => by simp⟩
