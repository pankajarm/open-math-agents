import OMAStatements.S_mo_408083_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_408083_c2

variable {I : Type} [Fintype I]

private theorem cancel {A : Type} [Fintype A] (f : A → A → ℂ)
    (h : ∀ x y, f x y = -f y x) : (∑ x, ∑ y, f x y) = 0 := by
  have he : (∑ x, ∑ y, f x y) = -(∑ x, ∑ y, f x y) := by
    conv => lhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => h x y
  have h2 : (2:ℂ) * (∑ x, ∑ y, f x y) = 0 := by linear_combination he
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem bubble [DecidableEq I] (C : Tensor I) (ρ : ℂ)
    (h : ∀ i j, (∑ x : I × I, C x.1 x.2 i * C x.1 x.2 j) =
      if i = j then ρ else 0) :
    (∑ x : I × I, ∑ y : I × I, pair C x y ^ 2) = Fintype.card I * ρ^2 := by
  have key (x : I × I) (i : I) :
      (∑ y : I × I, pair C x y * C y.1 y.2 i) = C x.1 x.2 i * ρ := by
    simp only [pair, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, h]
    simp
  have row (x : I × I) :
      (∑ y : I × I, pair C x y ^ 2) =
      ∑ i, C x.1 x.2 i * (C x.1 x.2 i * ρ) := by
    simp_rw [pow_two]
    conv => lhs; arg 2; ext y; rhs; unfold pair
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← key x i, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  simp_rw [row, ← mul_assoc]
  simp_rw [← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [h, nsmul_eq_mul, pow_two, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_408083_c2.main := by
  intro I fi de C skew
  constructor
  · intro R
    unfold nine
    apply Finset.sum_eq_zero
    intro z _
    apply mul_eq_zero_of_right
    apply cancel
    intro x y
    rw [skew y.1 x.1 z.1, skew y.2.1 x.2.1 z.2.1, skew y.2.2 x.2.2 z.2.2]
    ring
  · intro ihx ρ hn
    rw [← bubble C ρ hn]
    unfold six
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    let f (y : I × I) := pair C x y * pair C (x.1, y.1) (x.2, y.2)
    have eq : (∑ y : I × I, f y.swap) = ∑ y, f y := Equiv.sum_comp (Equiv.prodComm I I) f
    change 2 * (∑ y, f y) = _
    rw [two_mul]
    conv => lhs; rhs; rw [← eq]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨a,b⟩ _
    have hs : pair C x (b,a) = -pair C x (a,b) := by
      simp only [pair, skew b a, mul_neg, Finset.sum_neg_distrib, neg_neg]
    have he : pair C x (a,b) =
        pair C (x.1,a) (x.2,b) - pair C (x.1,b) (x.2,a) :=
      ihx x.1 x.2 a b
    change pair C x (a,b) * pair C (x.1,a) (x.2,b) +
      pair C x (b,a) * pair C (x.1,b) (x.2,a) = _
    rw [hs, he]
    ring
