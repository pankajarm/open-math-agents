import OMAStatements.S_mo_152180_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_152180_c2

private theorem posRise {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {x : R} (hx : 0 < x) (n : Nat) : 0 < rise x n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih =>
    rw [rise]
    exact mul_pos ih (add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg _))

private theorem moments {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (u v : R) (hv : 0 < v) (b : Nat → R)
    (h : ∀ m : Nat, b (m+1) * (v+m) = b m * (u+m)) (i j : Nat) :
    b (i+j) = b i * rise (u+i) j / rise (v+i) j := by
  have hp : 0 < v+i := add_pos_of_pos_of_nonneg hv (Nat.cast_nonneg _)
  apply (eq_div_iff (ne_of_gt (posRise hp j))).mpr
  induction j with
  | zero => simp [rise]
  | succ j ih =>
    rw [rise, rise]
    have e := h (i+j)
    rw [Nat.cast_add, ← add_assoc v, ← add_assoc u] at e
    calc
      _ = b (i+j+1) * (v+i+j) * rise (v+i) j := by ring
      _ = b (i+j) * rise (v+i) j * (u+i+j) := by rw [e]; ring
      _ = _ := by rw [ih]; ring

theorem OMA.solution : type_of% @OMA.S_mo_152180_c2.main := by
  intro R inst ord strict a N k b ha ha' hN hk h i j
  have hv : 0 < (N:R)+2-a := by linarith [Nat.cast_nonneg (α := R) N]
  have e := moments (1-a) ((N:R)+2-a) hv b h
  have first : b i = b 0 * rise (1-a) i / rise ((N:R)+2-a) i := by
    simpa using e 0 i
  rw [e i j, first]
  unfold gauss
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
