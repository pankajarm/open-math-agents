import OMAStatements.S_oeis_a192252_c2
import Mathlib

/-
Conjunct (i): the proof of the former edition upstream (credited there to @dreadloop,
upstream PR 293381), unchanged. Conjuncts (ii) and (iii): new.
-/

namespace C2A192252
open Polynomial OMA.S_oeis_a192252_c2

theorem recur : ∀ n : ℕ, 3 ≤ n →
      a n + (-(n : ℤ) - 1) * a (n - 1) - (n : ℤ) * ((n : ℤ) - 2) * a (n - 2)
        + (n : ℤ) * ((n : ℤ) - 1) * a (n - 3) = 0 := by
  let Q : ℤ[X] := X^2-X-1
  let F := lcoeff ℤ 0 ∘ₗ modByMonicHom Q
  rintro (_ | _ | _ | k) hn <;> try omega
  have E : p (k+3) - (k+4) • p (k+2) - ((k+3)*(k+1)) • p (k+1) +
      ((k+3)*(k+2)) • p k =
      Q * (C ((k+3).factorial : ℤ) * X^(k+1)) := by
    simp [p, Finset.sum_range_succ, Nat.factorial_succ, pow_succ, Q]
    ring
  have H := congrArg F E
  simp only [map_add, map_sub, map_nsmul] at H
  simp [F, modByMonicHom, self_mul_modByMonic (show Q.Monic by dsimp [Q]; monicity!)] at H
  simp [a]
  unfold Q at H
  linear_combination H

theorem Qmonic : (X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!

theorem Qdeg : (X ^ 2 - X - 1 : ℤ[X]).degree = 2 := by compute_degree!

theorem dvd_pow (k : ℕ) :
    (X ^ 2 - X - 1 : ℤ[X]) ∣
      X ^ (k + 1) - (C (Nat.fib (k + 1) : ℤ) * X + C (Nat.fib k : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : X ^ (k + 1 + 1) - (C (Nat.fib (k + 1 + 1) : ℤ) * X + C (Nat.fib (k + 1) : ℤ)) =
        X * (X ^ (k + 1) - (C (Nat.fib (k + 1) : ℤ) * X + C (Nat.fib k : ℤ))) +
          C (Nat.fib (k + 1) : ℤ) * (X ^ 2 - X - 1) := by
      rw [Nat.fib_add_two]
      push_cast
      simp only [C_add]
      ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_left _ _)

theorem pow_mod (k : ℕ) :
    (X ^ (k + 1) : ℤ[X]) %ₘ (X ^ 2 - X - 1) = C (Nat.fib (k + 1) : ℤ) * X + C (Nat.fib k : ℤ) := by
  rw [modByMonic_eq_of_dvd_sub Qmonic (dvd_pow k)]
  rw [(modByMonic_eq_self_iff Qmonic).2]
  rw [Qdeg]
  have h1 : (C (Nat.fib (k + 1) : ℤ) * X + C (Nat.fib k : ℤ)).degree ≤ 1 := by compute_degree
  exact lt_of_le_of_lt h1 (by decide)

theorem a_succ (n : ℕ) : a (n + 1) = a n + b (n + 1) := by
  have hp : p (n + 1) = p n + C ((n + 1).factorial : ℤ) * X ^ (n + 1) := by
    simp [p, Finset.sum_range_succ]
  simp only [a, hp, add_modByMonic, coeff_add]
  congr 1
  rw [← smul_eq_C_mul, smul_modByMonic, pow_mod]
  simp [b]

theorem a_zero : a 0 = 1 := by
  have : (p 0) = 1 := by simp [p]
  simp only [a, this]
  rw [(modByMonic_eq_self_iff Qmonic).2]
  · simp
  · rw [Qdeg]; simp

theorem sum_formula (n : ℕ) : a n = ∑ k ∈ Finset.range (n + 1), b k := by
  induction n with
  | zero => simp [a_zero, b]
  | succ n ih => rw [a_succ, ih, Finset.sum_range_succ _ (n + 1)]

theorem coef (m : ℕ) : (b (m + 1) : ℚ) / ((m + 1).factorial : ℚ) = Nat.fib m := by
  simp only [b]
  push_cast
  have : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem egf : PowerSeries.mk (fun n => (b n : ℚ) / (n.factorial : ℚ)) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2) = 1 - PowerSeries.X := by
  ext n
  rw [mul_sub, mul_sub, mul_one, map_sub, map_sub, map_sub]
  rcases n with _ | _ | n
  · simp [b]
  · simp [b, PowerSeries.coeff_one, PowerSeries.coeff_mul_X_pow']
  · have h2 : PowerSeries.coeff (n + 1 + 1) ((PowerSeries.mk fun n => (b n : ℚ) / (n.factorial : ℚ)) * PowerSeries.X ^ 2) = PowerSeries.coeff n (PowerSeries.mk fun n => (b n : ℚ) / (n.factorial : ℚ)) :=
      PowerSeries.coeff_mul_X_pow _ 2 n
    have h1 := PowerSeries.coeff_succ_mul_X (n + 1) (PowerSeries.mk fun n => (b n : ℚ) / (n.factorial : ℚ))
    rw [h1, h2, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      PowerSeries.coeff_X, coef, coef]
    rcases n with _ | n
    · simp [b]
    · rw [coef, Nat.fib_add_two]; simp

end C2A192252

theorem OMA.solution : type_of% @OMA.S_oeis_a192252_c2.main :=
  ⟨C2A192252.recur, C2A192252.egf, C2A192252.sum_formula⟩
