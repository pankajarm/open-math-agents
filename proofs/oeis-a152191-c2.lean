import OMAStatements.S_oeis_a152191_c2
import Mathlib

/-
Route. Closed form: the proof on main of the earlier edition oeis-a152191 (Credit: @eltociear, shortened by
@StarrySky123123, pull request 404302; first proof @CubeJerry, pull request 30965), reused with credit and
stopped before the rounding step: with m = n - 1, U_m(x) = prod_{k=1}^m 2(x - cos(k pi/n)), and folding
k <-> n - k gives U_m(i/2) U_m(-i e/2) = raw n * e^(m % 2) with e^2 = -3. Generating function: the
denominator is 1 + 3X^2 + 8X^4 + 3X^6 + X^8, and b(m) = (-1)^m F(m+1) u(m) satisfies
b(m+8) + 3b(m+6) + 8b(m+4) + 3b(m+2) + b(m) = 0, because u(m) + u(m+2) + u(m+4) = 0, u(m+6) = u(m) and
3F(m+7) + F(m+1) = F(m+9) + 3F(m+3) = 8F(m+5); coefficients up to X^8 are checked one by one. Formula 3:
w (1 - 3X + 8X^2 - 3X^3 + X^4) = X^2 - 1 gives w = -1, -3, 0, 21, 55, ..., and a(10) = -F(10) = -55.
-/

namespace OMA.P_oeis_a152191_c2

open OMA.S_oeis_a152191_c2 Finset Polynomial.Chebyshev
open Complex (I I_sq)

theorem fold_product (m : ℕ) (f : ℝ → ℂ) :
    ∏ k ∈ range m, f (k + 1) =
      (∏ k ∈ Ico 1 (m / 2 + 1), f k * f (m + 1 - k)) * f ((m + 1) / 2) ^ (m % 2) := by
  induction m using Nat.twoStepInduction generalizing f with
  | zero | one => simp
  | more m a =>
    have := a fun x => f (x + 1)
    rw [prod_range_succ, prod_range_succ']
    simp [prod_range_succ', this, prod_Ico_eq_prod_range]
    ring_nf
    ring_nf

theorem chebyshev_values (e : ℂ) (h : e ^ 2 = -3) (m : ℕ) :
    (U ℂ m).eval (I / 2) = I ^ m * Nat.fib (m + 1) ∧
    (U ℂ m).eval (-I * e / 2) = I ^ m * coeff m * e ^ (m % 2) := by
  induction m using Nat.twoStepInduction with
  | zero | one => simp [coeff]; try grind
  | more m =>
    have : m % 6 < 6 := by omega
    interval_cases h : m % 6 <;>
      simp [U_add_two, Nat.fib_add_two, coeff, h, Nat.add_mod, show m % 2 = m % 6 % 2 by omega] at * <;>
      grind [I_sq]

open Polynomial Real in
theorem exact (m : ℕ) :
    raw (m + 1) = (((-1 : ℤ) ^ (m + 1 + 1) * (Nat.fib (m + 1) : ℤ) * OMA.S_oeis_a152191_c2.coeff (m + 1 - 1) : ℤ) : ℝ) := by
  obtain ⟨e, h⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) two_pos
  let c t := cos (t * π / (m + 1))
  have P (x : ℂ) : (U ℂ m).eval x = ∏ k ∈ range m, 2 * (x - c (k + 1)) := by
    have r := (roots_U_real m).trans (roots_U_real_nodup m).dedup
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := U ℝ m) (by simp [r])
    rw [← map_U Complex.ofRealHom, ← this]
    simp [c, r, prod_mul_distrib, eval_map, eval₂_multiset_prod]
    rfl
  have z := fold_product m fun t => 2 * (I / 2 - c t) * (2 * (-I * e / 2 - c t))
  have s t : c (m + 1 - t) = -c t := by
    simp only [c, ← cos_pi_sub]
    congr
    field_simp
  have s' := s ((m + 1) / 2)
  rw [sub_half, self_eq_neg] at s'
  rw [prod_mul_distrib, ← P, ← P, (chebyshev_values e h m).1, (chebyshev_values e h m).2] at z
  simp [s, s'] at z
  have w : _ = (raw (m + 1) : ℂ) * e ^ (m % 2) := z.trans (by
    congr 2
    · simp [c, raw, Complex.sin_sq]
      congr! 1
      grind [I_sq]
    · grind [I_sq])
  have : e ^ (m % 2) ≠ 0 := by aesop
  apply Complex.ofReal_injective
  push_cast
  grind [mul_pow I I m, Complex.I_mul_I]


/-- The closed form at `m + 1`, as a function of `m`. -/
def b (m : ℕ) : ℤ := (-1 : ℤ) ^ (m + 1 + 1) * (Nat.fib (m + 1) : ℤ) * OMA.S_oeis_a152191_c2.coeff (m + 1 - 1)

theorem u6 (m : ℕ) : OMA.S_oeis_a152191_c2.coeff (m + 6) = OMA.S_oeis_a152191_c2.coeff m := by
  unfold OMA.S_oeis_a152191_c2.coeff; rw [show (m + 6) % 6 = m % 6 by omega]

theorem usum (m : ℕ) : OMA.S_oeis_a152191_c2.coeff m + OMA.S_oeis_a152191_c2.coeff (m + 2) +
    OMA.S_oeis_a152191_c2.coeff (m + 4) = 0 := by
  unfold OMA.S_oeis_a152191_c2.coeff
  rw [show (m + 2) % 6 = (m % 6 + 2) % 6 by omega, show (m + 4) % 6 = (m % 6 + 4) % 6 by omega]
  have : m % 6 < 6 := by omega
  interval_cases m % 6 <;> rfl

theorem brec (m : ℕ) : b (m + 8) + 3 * b (m + 6) + 8 * b (m + 4) + 3 * b (m + 2) + b m = 0 := by
  unfold b
  simp only [show m + 8 + 1 - 1 = (m + 2) + 6 by omega, show m + 6 + 1 - 1 = m + 6 by omega,
    show m + 4 + 1 - 1 = m + 4 by omega, show m + 2 + 1 - 1 = m + 2 by omega, show m + 1 - 1 = m by omega,
    u6]
  have f2 := Nat.fib_add_two (n := m + 1)
  have f3 := Nat.fib_add_two (n := m + 2)
  have f4 := Nat.fib_add_two (n := m + 3)
  have f5 := Nat.fib_add_two (n := m + 4)
  have f6 := Nat.fib_add_two (n := m + 5)
  have f7 := Nat.fib_add_two (n := m + 6)
  have f8 := Nat.fib_add_two (n := m + 7)
  simp only [show m + 1 + 2 = m + 3 by omega, show m + 2 + 2 = m + 4 by omega, show m + 3 + 2 = m + 5 by omega,
    show m + 4 + 2 = m + 6 by omega, show m + 5 + 2 = m + 7 by omega, show m + 6 + 2 = m + 8 by omega,
    show m + 7 + 2 = m + 9 by omega, show m + 1 + 1 = m + 2 by omega] at f2 f3 f4 f5 f6 f7 f8
  simp only [show m + 8 + 1 = m + 9 by omega, show m + 6 + 1 = m + 7 by omega, show m + 4 + 1 = m + 5 by omega,
    show m + 2 + 1 = m + 3 by omega]
  have hs : ∀ j : ℕ, (-1 : ℤ) ^ (m + j + 1 + 1) = (-1) ^ m * (-1) ^ j := fun j => by
    rw [show m + j + 1 + 1 = m + j + 2 by omega, pow_add, pow_add]; norm_num
  rw [hs 8, hs 6, hs 4, hs 2, show m + 1 + 1 = m + 0 + 1 + 1 by omega, hs 0]
  have us := usum m
  push_cast [f2, f3, f4, f5, f6, f7, f8]
  linear_combination (8 * (-1 : ℤ) ^ m * (2 * (Nat.fib (m + 1) : ℤ) + 3 * Nat.fib (m + 2))) * us

open PowerSeries in
theorem gf : PowerSeries.mk raw * ((X ^ 4 - X ^ 3 + 2 * X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + 2 * X ^ 2 - X + 1)) =
    (X ^ 4 - X ^ 3 + 2 * X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + 2 * X ^ 2 - X + 1) -
      X * (X - 1) * (X ^ 2 - X + 1) * (1 + X) ^ 3 := by
  set A := PowerSeries.mk raw
  have hL : A * ((X ^ 4 - X ^ 3 + 2 * X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + 2 * X ^ 2 - X + 1)) =
      A + 3 * (A * X ^ 2) + 8 * (A * X ^ 4) + 3 * (A * X ^ 6) + A * X ^ 8 := by ring
  have hR : ((X ^ 4 - X ^ 3 + 2 * X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + 2 * X ^ 2 - X + 1) -
      X * (X - 1) * (X ^ 2 - X + 1) * (1 + X) ^ 3 : ℝ⟦X⟧) =
      1 + X ^ 1 + 4 * X ^ 2 - X ^ 3 + 8 * X ^ 4 + X ^ 5 + 2 * X ^ 6 - X ^ 7 + X ^ 8 := by ring
  rw [hL, hR]
  ext n
  have h2 : ∀ f : ℝ⟦X⟧, coeff n (2 * f) = 2 * coeff n f := fun f => by rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]
  have h3 : ∀ f : ℝ⟦X⟧, coeff n (3 * f) = 3 * coeff n f := fun f => by rw [← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul]
  have h4 : ∀ f : ℝ⟦X⟧, coeff n (4 * f) = 4 * coeff n f := fun f => by rw [← map_ofNat PowerSeries.C 4, PowerSeries.coeff_C_mul]
  have h8 : ∀ f : ℝ⟦X⟧, coeff n (8 * f) = 8 * coeff n f := fun f => by rw [← map_ofNat PowerSeries.C 8, PowerSeries.coeff_C_mul]
  simp only [map_add, map_sub, coeff_mul_X_pow', h2, h3, h4, h8, PowerSeries.coeff_X_pow, A,
    PowerSeries.coeff_mk, PowerSeries.coeff_one]
  have e : ∀ m : ℕ, raw (m + 1) = (b m : ℝ) := exact
  have r0 : raw 0 = 1 := by simp [raw]
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> simp [e, r0, b, OMA.S_oeis_a152191_c2.coeff, Nat.fib_add_two] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    simp only [show 2 ≤ m + 9 by omega, show 4 ≤ m + 9 by omega, show 6 ≤ m + 9 by omega,
      show 8 ≤ m + 9 by omega, if_true]
    simp only [show m + 9 ≠ 0 by omega, show m + 9 ≠ 1 by omega, show m + 9 ≠ 2 by omega,
      show m + 9 ≠ 3 by omega, show m + 9 ≠ 4 by omega, show m + 9 ≠ 5 by omega, show m + 9 ≠ 6 by omega,
      show m + 9 ≠ 7 by omega, show m + 9 ≠ 8 by omega, if_false]
    rw [show m + 9 - 2 = (m + 6) + 1 by omega, show m + 9 - 4 = (m + 4) + 1 by omega,
      show m + 9 - 6 = (m + 2) + 1 by omega, show m + 9 - 8 = m + 1 by omega,
      show m + 9 = (m + 8) + 1 by omega, e, e, e, e, e]
    have := brec m
    have c : ((b (m + 8) + 3 * b (m + 6) + 8 * b (m + 4) + 3 * b (m + 2) + b m : ℤ) : ℝ) = 0 := by
      rw [this]; simp
    push_cast at c
    linarith

open PowerSeries in
theorem w4 : coeff 4 OMA.S_oeis_a152191_c2.w = 55 := by
  set Q : ℝ⟦X⟧ := 8 * X ^ 2 + 1 - 3 * X + X ^ 4 - 3 * X ^ 3
  have hQ : constantCoeff Q ≠ 0 := by simp [Q]
  have hw : OMA.S_oeis_a152191_c2.w * Q = (X - 1) * (X + 1) := by
    unfold OMA.S_oeis_a152191_c2.w
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hQ, mul_one]
  set W := OMA.S_oeis_a152191_c2.w
  have hL : W * Q = W - 3 * (W * X ^ 1) + 8 * (W * X ^ 2) - 3 * (W * X ^ 3) + W * X ^ 4 := by
    simp only [Q]; ring
  have hR : ((X - 1) * (X + 1) : ℝ⟦X⟧) = X ^ 2 - 1 := by ring
  rw [hL, hR] at hw
  have E : ∀ n : ℕ, coeff n (W - 3 * (W * X ^ 1) + 8 * (W * X ^ 2) - 3 * (W * X ^ 3) + W * X ^ 4) =
      coeff n ((X : ℝ⟦X⟧) ^ 2 - 1) := fun n => by rw [hw]
  have h3 : ∀ n, ∀ f : ℝ⟦X⟧, coeff n (3 * f) = 3 * coeff n f := fun n f => by rw [← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul]
  have h8 : ∀ n, ∀ f : ℝ⟦X⟧, coeff n (8 * f) = 8 * coeff n f := fun n f => by rw [← map_ofNat PowerSeries.C 8, PowerSeries.coeff_C_mul]
  have e0 := E 0
  have e1 := E 1
  have e2 := E 2
  have e3 := E 3
  have e4 := E 4
  simp [coeff_mul_X_pow', h3, h8, PowerSeries.coeff_X_pow, PowerSeries.coeff_one] at e0 e1 e2 e3 e4
  linarith

theorem item3 : ¬ ∀ n : ℕ, 2 ≤ n → raw (2 * n) = PowerSeries.coeff (n - 1) OMA.S_oeis_a152191_c2.w := by
  intro h
  have h5 := h 5 (by norm_num)
  rw [w4, show 2 * 5 = 9 + 1 by norm_num, exact 9] at h5
  norm_num [Nat.fib_add_two, OMA.S_oeis_a152191_c2.coeff] at h5

end OMA.P_oeis_a152191_c2

open OMA.P_oeis_a152191_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a152191_c2.main := by
  refine ⟨fun n hn => ?_, gf, item3⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact exact m
