import OMAStatements.S_mo_117692_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_117692_c2

theorem OMA.solution : type_of% @OMA.S_mo_117692_c2.main := by
  intro n
  constructor
  · intro K _ a u v r t
    have scale : incidence (fun i => t * a i) (r*u) (r*v) =
        (r^n * t) * incidence a u v := by
      unfold incidence
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have h : r ^ i.val * r ^ (n - i.val) = r ^ n := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
      rw [mul_pow, mul_pow, ← h]
      ring
    refine ⟨scale, ?_⟩
    intro hr ht
    rw [scale]
    exact mul_eq_zero_iff_left (mul_ne_zero (pow_ne_zero n hr) ht)
  · intro R _ x H hx hH D
    have term (j : ℕ) : D^(j+1) = H^(j+1) + (j+1 : R)*n*x*H^j := by
      induction j with
      | zero => simp [D, add_comm]
      | succ j ih =>
        rw [pow_succ D (j+1), ih, Nat.cast_succ]
        unfold D
        calc
          _ = H^(j+1+1) + (j + 1 + 1 : R)*n*x*H^(j+1) +
              (j+1 : R)*n^2*H^j*x^2 := by ring
          _ = _ := by rw [hx, mul_zero, add_zero]
    have nil : D^(n+2) = 0 := by
      rw [term (n+1), pow_succ H (n+1), hH, zero_mul, mul_zero, add_zero]
    let S := ∑ j ∈ Finset.range (n+2), D^j
    have inv : (1-D)*S = 1 := by
      unfold S
      rw [mul_neg_geom_sum, nil, sub_zero]
    refine ⟨term, ?_, by rw [term, hH, zero_add]⟩
    intro C
    constructor
    · intro hc
      change C = S
      calc
        C = C*((1-D)*S) := by rw [inv, mul_one]
        _ = ((1-D)*C)*S := by ring
        _ = S := by rw [hc, one_mul]
    · intro hc
      rw [hc]
      exact inv
