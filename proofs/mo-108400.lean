import OMAStatements.S_mo_108400
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_108400.main := by
  intro K _ h2
  have h4 : (4 : K) ≠ 0 := by
    have : (4:K) = 2*2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N L P Λ m z t
    constructor
    · intro h; linear_combination 4 * h
    · intro h
      apply mul_left_cancel₀ h4
      linear_combination h
  · intro N A B C hA hB hC
    constructor
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_pow_le.trans ?_
        omega
      · refine natDegree_mul_le.trans ?_
        have : (4 * A).natDegree ≤ N + 1 := by
          refine natDegree_mul_le.trans ?_
          have : (4 : K[X]).natDegree = 0 := natDegree_ofNat 4
          omega
        omega
    · intro t v hAt
      simp only [eval_sub, eval_pow, eval_mul, eval_ofNat]
      constructor
      · intro h; linear_combination (4 * A.eval t) * h
      · intro h
        apply mul_left_cancel₀ (mul_ne_zero h4 hAt)
        linear_combination h
  · intro A A1 B D t0 hA h1
    have e0 : A.eval t0 = 0 := by simp [hA]
    have e1 : A.derivative.eval t0 = A1.eval t0 := by
      simp [hA, derivative_mul]
    rw [e0, e1, div_pow]
    congr 1 <;> ring
  · intro u Λ f
    constructor
    · simp only [f, map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    · intro hΛ
      have ev : ∀ z : K, f.eval z = (z^2 - u)^2 - 4 * Λ^4 := by
        intro z; simp [f]
      have dv : ∀ z : K, f.derivative.eval z = 2 * (z^2 - u) * (2 * z) := by
        intro z
        simp [f, derivative_pow, map_ofNat]
      constructor
      · rintro ⟨z, hz, hd⟩
        rw [ev] at hz
        rw [dv] at hd
        rcases mul_eq_zero.1 hd with hd | hd
        · have hzu : z^2 - u = 0 := (mul_eq_zero.1 hd).resolve_left h2
          rw [hzu] at hz
          have : 4 * Λ^4 = 0 := by linear_combination -hz
          exact absurd this (mul_ne_zero h4 (pow_ne_zero _ hΛ))
        · have hz0 : z = 0 := (mul_eq_zero.1 hd).resolve_left h2
          subst hz0
          have : (u - 2 * Λ^2) * (u - -2 * Λ^2) = 0 := by linear_combination hz
          rcases mul_eq_zero.1 this with h | h
          · left; exact sub_eq_zero.1 h
          · right; exact sub_eq_zero.1 h
      · intro h
        refine ⟨0, ?_, ?_⟩
        · rw [ev]
          rcases h with h | h <;> rw [h] <;> ring
        · rw [dv]; ring
