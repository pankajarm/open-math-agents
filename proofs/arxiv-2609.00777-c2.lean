import OMAStatements.S_arxiv_2609_00777_c2
import Mathlib

open Polynomial Polynomial.Chebyshev

open OMA.S_arxiv_2609_00777_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_00777_c2.main := by
  intro ι _ s hs0 a ha r k
  have hs : s ≠ 0 := ne_of_gt hs0
  have key : ∀ (f : ι) (n : ℕ),
      unitaryNorm s (a f) n = (U ℝ (n : ℤ)).eval (unitaryNorm s (a f) 1 / 2) := by
    intro f
    have h0 := (ha f).1
    have hrec := (ha f).2
    have step : ∀ n : ℕ,
        (unitaryNorm s (a f) n = (U ℝ (n : ℤ)).eval (unitaryNorm s (a f) 1 / 2)) ∧
        (unitaryNorm s (a f) (n + 1) = (U ℝ ((n : ℤ) + 1)).eval (unitaryNorm s (a f) 1 / 2)) := by
      intro n
      induction n with
      | zero =>
        constructor
        · simp [unitaryNorm, h0]
        · simp only [Nat.cast_zero, zero_add, U_one, eval_mul, eval_ofNat, eval_X, unitaryNorm,
            pow_one]
          ring
      | succ n ih =>
        refine ⟨by simpa using ih.2, ?_⟩
        have h2 : unitaryNorm s (a f) (n + 2)
            = unitaryNorm s (a f) 1 * unitaryNorm s (a f) (n + 1) - unitaryNorm s (a f) n := by
          simp only [unitaryNorm]
          rw [hrec n]
          field_simp
          ring
        have hcast : ((n : ℤ) + 1 + 1) = ((n : ℤ) + 2) := by ring
        rw [show ((n : ℕ) + 1 + 1 : ℕ) = n + 2 from rfl] at h2 ⊢
        rw [h2, ih.1, ih.2]
        push_cast
        rw [hcast, U_add_two]
        simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
        ring
    exact fun n => (step n).1
  refine ⟨fun f => key f k, ?_⟩
  have hev : ∀ x : ℝ, (U ℝ (k : ℤ)).eval (x / 2)
      = ∑ j ∈ Finset.range (k + 1), (U ℝ (k : ℤ)).coeff j / 2 ^ j * x ^ j := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (n := k + 1) (by rw [natDegree_U_natCast]; omega)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow]
    ring
  have hexp : ∀ f : ι, r f * unitaryNorm s (a f) k
      = ∑ j ∈ Finset.range (k + 1),
          (U ℝ (k : ℤ)).coeff j / 2 ^ j * r f * unitaryNorm s (a f) 1 ^ j := by
    intro f
    rw [key f k, hev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun f _ => hexp f, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => by ring
