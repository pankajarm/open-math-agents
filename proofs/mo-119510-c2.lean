import OMAStatements.S_mo_119510_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.Ring

open OMA.S_mo_119510_c2

theorem OMA.solution : type_of% @OMA.S_mo_119510_c2.main := by
  intro n _ a hp hd
  have inj : Function.Injective a := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact ((hd i j hij).ne h.symm).elim
    · exact hij
    · exact ((hd j i hij).ne h).elim
  have sgn : ∀ i j : ℕ, (1 - a j / a i < 0 ↔ j < i) := by
    intro i j
    rw [sub_neg, one_lt_div₀ (hp i)]
    constructor
    · intro h
      rcases lt_trichotomy i j with e | e | e
      · exact (lt_asymm h (hd i j e)).elim
      · subst j
        exact (lt_irrefl _ h).elim
      · exact e
    · exact hd j i
  have prod : ∀ i N, indexAt a i N = (-1:ℤ)^(min i N) := by
    intro i N
    induction N with
    | zero => simp [indexAt]
    | succ N ih =>
      unfold indexAt at ih ⊢
      rw [Finset.prod_range_succ, ih]
      by_cases h : N < i
      · rw [if_neg h.ne, if_pos ((sgn i N).mpr h),
            min_eq_right (by omega), min_eq_right (by omega), pow_succ]
      · rw [if_neg ((sgn i N).not.mpr h), ite_self, mul_one,
            min_eq_left (by omega), min_eq_left (by omega)]
  have val : ∀ i, i < 2*n+1 → indexAt a i (2*n+1) = (-1:ℤ)^i := by
    intro i h
    rw [prod, min_eq_left h.le]
  refine ⟨?_, ?_, val, ?_⟩
  · rintro x ⟨i,hi⟩
    constructor
    · rintro ⟨c,hc⟩
      refine ⟨i,hi,?_⟩
      intro j hj
      exact Fin.ext (inj ((mul_right_cancel₀ hj (hc j)).trans
          (mul_right_cancel₀ hi (hc i)).symm))
    · rintro ⟨j,_,hj⟩
      refine ⟨a j.val, ?_⟩
      intro k
      by_cases h : x k = 0
      · rw [h, mul_zero, mul_zero]
      · rw [hj k h]
  · intro i j hij
    refine ⟨?_, sgn i j⟩
    intro h
    exact hij (inj ((div_eq_one_iff_eq (hp i).ne').mp (sub_eq_zero.mp h).symm).symm)
  · have alt : ∀ k : ℕ, (∑ i ∈ Finset.range (2*k+1), (-1:ℤ)^i) = 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2*(k+1)+1=2*k+1+1+1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, ih, pow_succ _ (2*k+1)]
        ring
    refine Eq.trans ?_ (alt n)
    exact Finset.sum_congr rfl (fun i hi => val i (Finset.mem_range.mp hi))
