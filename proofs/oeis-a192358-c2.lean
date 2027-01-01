import OMAStatements.S_oeis_a192358_c2
import Mathlib

/-
Route. The recurrence: the proof of the earlier edition oeis-a192358, copied from
proofs/oeis-a192358.lean on upstream main (merged proof pull request 10752 by @AH64-dll): both
X + 3 and X - 3 are roots of (t^2 - 7t + 11)(t^2 + 5t + 5) modulo X^2 - X - 1. The generating
function (new here): a(1..4) = 0, 1, 1, 29 by reducing p(0..3) by hand, then the coefficient of
x^n of the product with 1 - 2x - 19x^2 + 20x^3 + 55x^4 vanishes for n >= 5 by the recurrence.
-/

namespace OMA.P_oeis_a192358_c2

open Polynomial OMA.S_oeis_a192358_c2

theorem q_monic : (X ^ 2 - X - 1 : ℚ[X]).Monic := by monicity!

theorem q_deg : (X ^ 2 - X - 1 : ℚ[X]).degree = 2 := by compute_degree!

/-- The reduction of a polynomial congruent to `C u + C v * X`. -/
theorem red (f : ℚ[X]) (u v : ℚ) (h : (X ^ 2 - X - 1 : ℚ[X]) ∣ f - (C v * X + C u)) :
    (f %ₘ (X ^ 2 - X - 1)).coeff 1 = v := by
  rw [modByMonic_eq_of_dvd_sub q_monic h,
    (modByMonic_eq_self_iff q_monic).2 (by rw [q_deg]; exact degree_linear_lt)]
  simp

theorem hC : (C (1 / 2) : ℚ[X]) * 2 = 1 := by
  rw [show (2 : ℚ[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num

theorem a1 : a 1 = 0 := by
  unfold a; apply red _ 1 0
  exact ⟨0, by simp only [p, map_ofNat, map_one, map_zero]; linear_combination hC⟩

theorem a2 : a 2 = 1 := by
  unfold a; apply red _ 0 1
  exact ⟨0, by simp only [p, map_ofNat, map_one, map_zero]; linear_combination X * hC⟩

theorem a3 : a 3 = 1 := by
  unfold a; apply red _ 10 1
  exact ⟨1, by simp only [p, map_ofNat, map_one]; linear_combination (X ^ 2 + 9) * hC⟩

theorem a4 : a 4 = 29 := by
  unfold a; apply red _ 1 29
  exact ⟨X + 1, by
    simp only [p, map_ofNat, map_one]; linear_combination (X ^ 3 + 27 * X) * hC⟩

/-- The recurrence: the proof of the earlier edition (see the header). -/
theorem rec : ∀ n : ℕ, 4 < n →
    a n = 2 * a (n - 1) + 19 * a (n - 2) - 20 * a (n - 3) - 55 * a (n - 4) := by
  rintro (_|_|_|_|_|k) _ <;> try omega
  have h n : a n = lcoeff ℚ 1 (modByMonicHom _ (p (n - 1))) := rfl
  simp only [h, ← smul_eq_mul, ← map_smul, ← map_add, ← map_sub]
  congr 1
  exact modByMonic_eq_of_dvd_sub (by monicity!)
    ⟨C (1 / 2) * ((X + 3) ^ k * (X ^ 2 + 11 * X + 29) + (X - 3) ^ k * (X ^ 2 - 13 * X + 41)), by
      simp [p, smul_eq_C_mul, map_ofNat]; ring⟩

theorem gf_of (f : ℕ → ℚ) (h0 : f 0 = 0) (h1 : f 1 = 0) (h2 : f 2 = 1) (h3 : f 3 = 1)
    (h4 : f 4 = 29)
    (hr : ∀ k, f (k + 5) = 2 * f (k + 4) + 19 * f (k + 3) - 20 * f (k + 2) - 55 * f (k + 1)) :
    PowerSeries.mk f *
        ((5 * PowerSeries.X ^ 2 + 5 * PowerSeries.X + 1) *
          (11 * PowerSeries.X ^ 2 - 7 * PowerSeries.X + 1)) =
      PowerSeries.X ^ 2 * (8 * PowerSeries.X ^ 2 - PowerSeries.X + 1) := by
  have e : PowerSeries.mk f * ((5 * PowerSeries.X ^ 2 + 5 * PowerSeries.X + 1) *
          (11 * PowerSeries.X ^ 2 - 7 * PowerSeries.X + 1)) =
      PowerSeries.mk f - (2 : ℚ) • (PowerSeries.mk f * PowerSeries.X ^ 1)
        - (19 : ℚ) • (PowerSeries.mk f * PowerSeries.X ^ 2)
        + (20 : ℚ) • (PowerSeries.mk f * PowerSeries.X ^ 3)
        + (55 : ℚ) • (PowerSeries.mk f * PowerSeries.X ^ 4) := by
    simp only [PowerSeries.smul_eq_C_mul, map_ofNat]; ring
  have e2 : (PowerSeries.X ^ 2 * (8 * PowerSeries.X ^ 2 - PowerSeries.X + 1) : PowerSeries ℚ) =
      (8 : ℚ) • PowerSeries.X ^ 4 - PowerSeries.X ^ 3 + PowerSeries.X ^ 2 := by
    simp only [PowerSeries.smul_eq_C_mul, map_ofNat]; ring
  rw [e, e2]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, smul_eq_mul]
  rcases n with _ | _ | _ | _ | _ | k
  · simp [h0]
  · simp [h0, h1]
  · simp [h0, h1, h2]
  · simp [h0, h1, h2, h3]; norm_num
  · simp [h0, h1, h2, h3, h4]; norm_num
  · simp only [show ¬ (k + 5 = 4) by omega, show ¬ (k + 5 = 3) by omega,
      show ¬ (k + 5 = 2) by omega, if_false, if_pos (show 1 ≤ k + 5 by omega),
      if_pos (show 2 ≤ k + 5 by omega), if_pos (show 3 ≤ k + 5 by omega),
      if_pos (show 4 ≤ k + 5 by omega), show k + 5 - 1 = k + 4 by omega,
      show k + 5 - 2 = k + 3 by omega, show k + 5 - 3 = k + 2 by omega,
      show k + 5 - 4 = k + 1 by omega, hr k]
    ring

theorem gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n) *
        ((5 * PowerSeries.X ^ 2 + 5 * PowerSeries.X + 1) *
          (11 * PowerSeries.X ^ 2 - 7 * PowerSeries.X + 1)) =
      PowerSeries.X ^ 2 * (8 * PowerSeries.X ^ 2 - PowerSeries.X + 1) := by
  apply gf_of
  · simp
  · simp [a1]
  · simp [a2]
  · simp [a3]
  · simp [a4]
  · intro k
    have r := rec (k + 5) (by omega)
    simp only [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
      show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega] at r
    simp only [show k + 5 ≠ 0 by omega, show k + 4 ≠ 0 by omega, show k + 3 ≠ 0 by omega,
      show k + 2 ≠ 0 by omega, show k + 1 ≠ 0 by omega, if_false]
    exact r

end OMA.P_oeis_a192358_c2

open OMA.P_oeis_a192358_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192358_c2.main := ⟨gf, rec⟩
