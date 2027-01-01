import OMAStatements.S_oeis_a158196_c2
import Mathlib

/-
Route. The first part is the proof of the earlier edition oeis-a158196 as on main (coefficient argument of
ivillar and jacksundaynature, normalization by kernl): one cancellation of X gives a relation linear in G
and S, and differentiating it together with S^2 = 1 - 4X eliminates S and S', which gives a first-order
differential equation for G. New here: differentiating that equation once more and combining,
(1 - 8X) * (L G - (9 - 28X)) = -2X * (first equation)' - 3 * (first equation), where L is the
second-order operator of the order-2 recurrence; cancelling 1 - 8X and reading off the coefficient of
X^n gives the order-2 recurrence for n ≥ 2.
-/

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a158196_c2.main := by
  intro S c G h1 _ h2 h3
  let : CharZero ℚ⟦X⟧ := (constantCoeff (R := ℚ)).charZero
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (-6 * X + 32 * X^2) * G = -1 + 4 * X + (1 - 8 * X) * S := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
    grind
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-3 * X + 52 * X^2 - 288 * X^3 + 512 * X^4) +
      G * (-3 + 38 * X - 176 * X^2 + 256 * X^3) = -3 + 20 * X - 32 * X^2 := by
    grind
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := congrArg (coeff (m + 3)) h
    rcases m with _ | m <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative,
      ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;> linarith
  · have e3 := congrArg (d⁄dX ℚ) h
    simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e3
    have T : d⁄dX ℚ (d⁄dX ℚ G) * (6 * X ^ 2 - 56 * X ^ 3 + 128 * X ^ 4) +
        d⁄dX ℚ G * (21 * X - 272 * X ^ 2 + 768 * X ^ 3) +
        G * (9 - 118 * X + 288 * X ^ 2) = 9 - 28 * X := by
      apply mul_left_cancel₀ (a := (1 - 8 * X : ℚ⟦X⟧))
        (ne_of_apply_ne constantCoeff (by simp))
      linear_combination (-2 * X) * e3 + (-3) * h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have T := congrArg (coeff (m + 2)) T
    rcases m with _ | _ | m <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative,
      ← map_ofNat (C : ℚ →+* _)] at T ⊢ <;> linarith
