import OMAStatements.S_mo_146245_c2
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.GroupWithZero.Basic

open OMA.S_mo_146245_c2

theorem OMA.solution : type_of% @OMA.S_mo_146245_c2.main := by
  intro A _ _ d C g graded orient ample
  have fix_h (hd : 2 < d) : g C.h = C.h := by
    have pos := ample hd
    rcases C.below 2 hd _ (graded 2 _ C.hyperplane) with hz | ⟨k,q,hk,he⟩
    · rw [hz, zero_mul, map_zero] at pos
      exact (lt_irrefl _ pos).elim
    have hk1 : k = 1 := by omega
    rw [hk1, pow_one] at he
    have hprod : C.h * C.h ^ (d - 1) = C.h ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [he, smul_mul_assoc, hprod, map_smul, smul_eq_mul] at pos
    have hp : 0 < q := by
      apply lt_of_not_ge
      intro hn
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn C.degree_pos.le)) pos
    have integral := orient (C.h ^ d)
    rw [map_pow, he, smul_pow, map_smul, smul_eq_mul] at integral
    have qd : q ^ d = 1 := mul_right_cancel₀ C.degree_pos.ne' (by
      rw [one_mul]; exact integral)
    have q1 := (pow_eq_one_iff_of_nonneg hp.le (by omega : d ≠ 0)).mp qd
    rw [he, q1, one_smul]
  have lower (j : ℕ) (hj : j < d) (x : A) (hx : x ∈ C.H j) : g x = x := by
    rcases C.below j hj x hx with hz | ⟨k,q,hk,he⟩
    · rw [hz, map_zero]
    rw [he, map_smul, map_pow]
    by_cases h : k = 0
    · simp [h]
    rw [fix_h (by omega)]
  refine ⟨fix_h, ?_⟩
  intro j hj x hx
  rcases lt_or_gt_of_ne hj with hlo | hhi
  · exact lower j hlo x hx
  by_cases ht : j ≤ 2 * d
  · apply C.duality j hhi ht _ (graded j _ hx) _ hx
    intro z hz
    have hz' := lower (2 * d - j) (by omega) z hz
    calc C.tr (g x * z) = C.tr (g (x * z)) := by rw [map_mul g x z, hz']
         _ = C.tr (x * z) := orient _
  · rw [C.vanishing j (by omega) x hx, map_zero]
