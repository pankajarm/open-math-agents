import OMAStatements.S_mo_116244_c2
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring

open OMA.S_mo_116244_c2

private theorem dropFactor {K : Type} [CommRing K] (x y : K) (c : Nat → K) (n : Nat) :
    horner y (factor x c) (n+1) = horner y c (n+1) - x*horner y c n := by
  induction n with
  | zero => simp [factor, horner]
  | succ n ih =>
    rw [horner, ih, factor]
    simp only [horner]
    ring

private theorem dropAll {K : Type} [CommRing K] (x : K) (L : List K)
    (c : Nat → K) (n : Nat) :
    total L (factor x c) (n+1) = total L c (n+1) - x*total L c n := by
  induction L with
  | nil => simp [total]
  | cons y L ih =>
    change horner y (factor x c) (n+1) + total L (factor x c) (n+1) =
      (horner y c (n+1) + total L c (n+1)) - x*(horner y c n + total L c n)
    rw [dropFactor, ih]
    ring

private theorem constCoeff {K : Type} [CommRing K] (L : List K) :
    coeff L 0 = 1 := by
  induction L with
  | nil => simp [coeff]
  | cons x L ih => simpa [coeff, factor] using ih

theorem OMA.solution : type_of% @OMA.S_mo_116244_c2.main := by
  intro K _ L
  induction L with
  | nil =>
    constructor
    · intro n
      cases n <;> simp [coeff, total]
    · simp [coeff]
  | cons x L ih =>
    constructor
    · intro n
      cases n with
      | zero =>
        have hzero (M : List K) (c : Nat → K) : total M c 0 = 0 := by
          induction M with
          | nil => simp [total]
          | cons y M hm => exact (zero_add _).trans hm
        rw [hzero, Nat.cast_zero, zero_mul, add_zero]
      | succ n =>
        change ((n+1 : Nat):K) * (coeff L (n+1) - x * coeff L n) +
          (horner x (factor x (coeff L)) (n+1) + total L (factor x (coeff L)) (n+1)) = 0
        rw [dropFactor, dropAll, horner]
        have hnext := eq_neg_of_add_eq_zero_right (ih.1 (n+1))
        have hprev := eq_neg_of_add_eq_zero_right (ih.1 n)
        rw [hnext, hprev, Nat.cast_succ]
        ring
    · simp only [List.map_cons, List.sum_cons, ih.2, coeff, factor, constCoeff]
      ring
