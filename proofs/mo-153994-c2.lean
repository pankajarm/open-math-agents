import OMAStatements.S_mo_153994_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

open OMA.S_mo_153994_c2

theorem OMA.solution : type_of% @OMA.S_mo_153994_c2.main := by
  intro K inst ord strict m n r hr p q
  have hr0 : r ≠ 0 := by linarith
  have sx (a : K) : (∑ _ : Fin (m+1), a) = p*a := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have sy (a : K) : (∑ _ : Fin (n+1), a) = q*a := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  constructor
  · intro x y
    constructor
    · rintro ⟨hne, hx, hy⟩
      let t := x 0 / r
      have X : ∀ i, x i = r*t := by
        intro i
        have eq : x i = x 0 := mul_left_cancel₀ hr0 ((hx i).trans (hx 0).symm)
        exact eq.trans (mul_div_cancel₀ (x 0) hr0).symm
      have X' : x = fun _ => r*t := funext X
      have Y : ∀ j, y j = p*t := by
        intro j
        apply mul_left_cancel₀ hr0
        rw [hy, X', sx]
        ring
      have Y' : y = fun _ => p*t := funext Y
      have ht : t ≠ 0 := by
        intro he
        rcases hne with ⟨i,hi⟩ | ⟨j,hj⟩
        · exact hi (by rw [X, he, mul_zero])
        · exact hj (by rw [Y, he, mul_zero])
      refine ⟨?_, t, ht, X, Y⟩
      apply mul_right_cancel₀ ht
      calc
        r*r*t = r*x 0 := by rw [X, mul_assoc]
        _ = ∑ j, y j := hx 0
        _ = p*q*t := by rw [Y', sy]; ring
    · rintro ⟨he, t, ht, X, Y⟩
      have X' : x = fun _ => r*t := funext X
      have Y' : y = fun _ => p*t := funext Y
      refine ⟨Or.inl ⟨0, by rw [X]; exact mul_ne_zero hr0 ht⟩, ?_, ?_⟩
      · intro i
        rw [X, Y', sy, ← mul_assoc, he]
        ring
      · intro j
        rw [Y, X', sx]
        ring
  · intro he
    constructor
    · nlinarith
    · intro s hs hs'
      have h : (s-r)*(s+r) = 0 := by nlinarith
      rcases mul_eq_zero.mp h with h | h <;> linarith
