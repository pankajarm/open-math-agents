import OMAStatements.S_oeis_a295687_c2
import Mathlib

/-!
Bala's series for A295687.

Write p for the golden ratio and r for its conjugate, u = p^n, v = r^n. By Binet's formula
F(nk) = (u^k - v^k) / sqrt 5, so the series is a combination of two series of the shape
Sum (k+1)^2 x^(k+1) = x (1 + x) / (1 - x)^3 at x = u / F(n+2) and x = v / F(n+2). Since
(F(n+2) - u) p^2 = F(n) and (F(n+2) - v) r^2 = F(n), the factor F(n)^3 clears the denominators and
F(n)^3 times the sum is (u (F(n+2) + u) p^6 - v (F(n+2) + v) r^6) / sqrt 5. On the other side
5 a(m) = 3 (p^m + r^m) + q(m) with q = -1, 7, 1, -7 of period 4, and the two sides agree.
-/

namespace P4A295687

open OMA.S_oeis_a295687_c2
open goldenRatio

/-- The part of period 4 of `5 a(m)`: the values -1, 7, 1, -7, repeated. -/
noncomputable def q : ℕ → ℝ
  | 0 => -1
  | 1 => 7
  | (m + 2) => -q m

theorem q_rec (m : ℕ) : q (m + 2) = -q m := by
  rw [q]

theorem q_zero : q 0 = -1 := by
  rw [q]

theorem q_one : q 1 = 7 := by
  rw [q]

theorem q_odd (n : ℕ) : q (2 * n + 1) = 7 * (-1 : ℝ) ^ n := by
  induction n with
  | zero => simp [q_one]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, q_rec, ih, pow_succ]
    ring

theorem a_rec (m : ℕ) : a (m + 4) = a (m + 3) + a (m + 1) + a m := by
  rw [a]

/-- The closed form `5 a(m) = 3 (p^m + r^m) + q(m)` for any two numbers with `p^2 = p + 1`,
`r^2 = r + 1` and `p + r = 1`, for four consecutive indices. -/
theorem closed_gen (p r : ℝ) (hp : p ^ 2 = p + 1) (hr : r ^ 2 = r + 1) (hadd : p + r = 1)
    (m : ℕ) :
    (5 * (a m : ℝ) = 3 * (p ^ m + r ^ m) + q m) ∧
    (5 * (a (m + 1) : ℝ) = 3 * (p ^ (m + 1) + r ^ (m + 1)) + q (m + 1)) ∧
    (5 * (a (m + 2) : ℝ) = 3 * (p ^ (m + 2) + r ^ (m + 2)) + q (m + 2)) ∧
    (5 * (a (m + 3) : ℝ) = 3 * (p ^ (m + 3) + r ^ (m + 3)) + q (m + 3)) := by
  induction m with
  | zero =>
    have e0 : (a 0 : ℝ) = 1 := by norm_num [a]
    have e1 : (a 1 : ℝ) = 2 := by norm_num [a]
    have e2 : (a 2 : ℝ) = 2 := by norm_num [a]
    have e3 : (a 3 : ℝ) = 1 := by norm_num [a]
    have q2 : q 2 = 1 := by
      rw [show (2 : ℕ) = 0 + 2 from rfl, q_rec, q_zero]
      norm_num
    have q3 : q 3 = -7 := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, q_rec, q_one]
    simp only [zero_add]
    rw [e0, e1, e2, e3, q_zero, q_one, q2, q3]
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · linear_combination (-3) * hadd
    · linear_combination (-3) * hp + (-3) * hr + (-3) * hadd
    · linear_combination (-3) * (p + 1) * hp + (-3) * (r + 1) * hr + (-6) * hadd
  | succ m ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    refine ⟨h1, h2, h3, ?_⟩
    have ha : (a (m + 1 + 3) : ℝ) = (a (m + 3) : ℝ) + (a (m + 1) : ℝ) + (a m : ℝ) := by
      rw [show m + 1 + 3 = m + 4 by ring, a_rec]
      push_cast
      ring
    have hq4 : q (m + 1 + 3) = q m := by
      rw [show m + 1 + 3 = (m + 2) + 2 by ring, q_rec, q_rec, neg_neg]
    have hq3 : q (m + 3) = -q (m + 1) := by
      rw [show m + 3 = (m + 1) + 2 by ring, q_rec]
    rw [ha, hq4]
    rw [hq3] at h3
    linear_combination h0 + h1 + h3 - 3 * p ^ m * (p ^ 2 + 1) * hp - 3 * r ^ m * (r ^ 2 + 1) * hr

/-- `Sum_{k >= 0} (k+1)^2 r^(k+1) = r (1 + r) / (1 - r)^3` for `|r| < 1`. -/
theorem sq_geom {r : ℝ} (hr : |r| < 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ (k + 1)) (r * (1 + r) / (1 - r) ^ 3) := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs]
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 hn
  have h1 := hasSum_choose_mul_geometric_of_norm_lt_one 1 hn
  have h := ((h2.mul_left 2).sub h1).mul_left r
  have hne : (1 - r) ≠ 0 := by
    have := (abs_lt.mp hr).2
    intro h0
    linarith
  have hfun : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ (k + 1)) =
      fun k : ℕ => r * (2 * ((((k + 2).choose 2 : ℕ) : ℝ) * r ^ k) -
        (((k + 1).choose 1 : ℕ) : ℝ) * r ^ k) := by
    funext k
    rw [Nat.cast_choose_two ℝ (k + 2), Nat.choose_one_right]
    push_cast
    ring
  have hval : r * (1 + r) / (1 - r) ^ 3 =
      r * (2 * (1 / (1 - r) ^ (2 + 1)) - 1 / (1 - r) ^ (1 + 1)) := by
    field_simp
    ring
  rw [hfun, hval]
  exact h

/-- The final algebra, with `u = φ^n`, `v = ψ^n`, `F2 = F(n+2)` and `A = a(2n+7)` as free
variables. -/
theorem key_algebra (u v F2 A : ℝ)
    (hsF2 : Real.sqrt 5 * F2 = φ ^ 2 * u - ψ ^ 2 * v)
    (h5A : 5 * A = 3 * (φ ^ 7 * u ^ 2 + ψ ^ 7 * v ^ 2) - 7 * (u * v)) :
    (u * (F2 + u) * φ ^ 6 - v * (F2 + v) * ψ ^ 6) / Real.sqrt 5 = A := by
  have hs2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [div_eq_iff hs0]
  apply mul_left_cancel₀ hs0
  linear_combination (u * φ ^ 6 - v * ψ ^ 6) * hsF2 +
    ((φ ^ 6 * u ^ 2 + ψ ^ 6 * v ^ 2 -
      (-2 * (φ * ψ) ^ 3 + 6 * (φ * ψ) ^ 2 - 7 * (φ * ψ) + 7) * (u * v)) / 4 - A) * hs2 - h5A

/-- If `(F2 - w) c = Fn` then `1 - w / F2 = Fn / (F2 c)`. -/
theorem ratio_aux {w F2 Fn c : ℝ} (hF2 : F2 ≠ 0) (hc : c ≠ 0) (h : (F2 - w) * c = Fn) :
    1 - w / F2 = Fn / (F2 * c) := by
  rw [← h]
  field_simp

theorem hasSum_main (n : ℕ) (hn : 1 ≤ n) :
    HasSum (fun k : ℕ => term n (k + 1)) ((a (2 * n + 7) : ℝ) / (Nat.fib n : ℝ) ^ 3) := by
  have hs0 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsne : Real.sqrt 5 ≠ 0 := hs0.ne'
  have hmul : φ * ψ = -1 := Real.goldenRatio_mul_goldenConj
  have hp2 : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hr2 : ψ ^ 2 = ψ + 1 := Real.goldenConj_sq
  have hadd : φ + ψ = 1 := Real.goldenRatio_add_goldenConj
  have hpne : φ ≠ 0 := Real.goldenRatio_pos.ne'
  have hrne : ψ ≠ 0 := Real.goldenConj_neg.ne
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = φ ^ n := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = ψ ^ n := ⟨_, rfl⟩
  obtain ⟨Fn, hFn⟩ : ∃ x : ℝ, x = (Nat.fib n : ℝ) := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ x : ℝ, x = (Nat.fib (n + 1) : ℝ) := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ x : ℝ, x = (Nat.fib (n + 2) : ℝ) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ x : ℝ, x = (a (2 * n + 7) : ℝ) := ⟨_, rfl⟩
  -- sizes
  have hFn1 : 1 ≤ Fn := by
    rw [hFn]
    exact_mod_cast Nat.fib_pos.mpr hn
  have hF11 : 1 ≤ F1 := by
    rw [hF1]
    exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
  have hF2eq : F2 = Fn + F1 := by
    rw [hF2, hFn, hF1, Nat.fib_add_two]
    push_cast
    ring
  have hFnpos : 0 < Fn := by linarith
  have hFnne : Fn ≠ 0 := hFnpos.ne'
  have hF2pos : 0 < F2 := by linarith
  have hF2ne : F2 ≠ 0 := hF2pos.ne'
  -- the two relations between `u`, `v` and the Fibonacci numbers
  have hB1 : F1 - ψ * Fn = u := by
    rw [hF1, hFn, hu]
    exact Real.fib_succ_sub_goldenConj_mul_fib n
  have hB2 : F1 - φ * Fn = v := by
    rw [hF1, hFn, hv]
    exact Real.fib_succ_sub_goldenRatio_mul_fib n
  have hxu : (F2 - u) * φ ^ 2 = Fn := by
    linear_combination φ ^ 2 * hF2eq + φ ^ 2 * hB1 + Fn * (φ * ψ - 1) * hmul - Fn * φ ^ 2 * hr2
  have hyv : (F2 - v) * ψ ^ 2 = Fn := by
    linear_combination ψ ^ 2 * hF2eq + ψ ^ 2 * hB2 + Fn * (φ * ψ - 1) * hmul - Fn * ψ ^ 2 * hp2
  have hsF2 : Real.sqrt 5 * F2 = φ ^ 2 * u - ψ ^ 2 * v := by
    rw [hF2, Real.coe_fib_eq (n + 2), hu, hv, pow_add, pow_add]
    field_simp
  -- the two ratios have absolute value less than 1
  have hupos : 0 < u := by
    rw [hu]
    exact pow_pos Real.goldenRatio_pos n
  have hult : u < F2 := by
    have h1 : 0 < (F2 - u) * φ ^ 2 := by
      rw [hxu]
      exact hFnpos
    have h2 : 0 < F2 - u := (mul_pos_iff_of_pos_right (pow_pos Real.goldenRatio_pos 2)).mp h1
    linarith
  have hvabs : |v| ≤ 1 := by
    rw [hv, abs_pow]
    refine pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [Real.neg_one_lt_goldenConj]
    · linarith [Real.goldenConj_neg]
  have hx : |u / F2| < 1 := by
    rw [abs_div, abs_of_pos hupos, abs_of_pos hF2pos, div_lt_one hF2pos]
    exact hult
  have hy : |v / F2| < 1 := by
    rw [abs_div, abs_of_pos hF2pos, div_lt_one hF2pos]
    linarith
  -- the series
  have hS := ((sq_geom hx).mul_left (1 / (Real.sqrt 5 * F2))).sub
    ((sq_geom hy).mul_left (1 / (Real.sqrt 5 * F2)))
  have hfun : (fun k : ℕ => term n (k + 1)) = fun k : ℕ =>
      1 / (Real.sqrt 5 * F2) * (((k + 1 : ℕ) : ℝ) ^ 2 * (u / F2) ^ (k + 1)) -
        1 / (Real.sqrt 5 * F2) * (((k + 1 : ℕ) : ℝ) ^ 2 * (v / F2) ^ (k + 1)) := by
    funext k
    unfold term
    rw [Real.coe_fib_eq (n * (k + 1)), pow_mul, pow_mul, ← hu, ← hv, ← hF2, div_pow, div_pow]
    field_simp
    ring
  -- the value of the sum
  have h1x : 1 - u / F2 = Fn / (F2 * φ ^ 2) := ratio_aux hF2ne (pow_ne_zero 2 hpne) hxu
  have h1y : 1 - v / F2 = Fn / (F2 * ψ ^ 2) := ratio_aux hF2ne (pow_ne_zero 2 hrne) hyv
  have huv : u * v = (-1 : ℝ) ^ n := by
    rw [hu, hv, ← mul_pow, hmul]
  have hq7 : q (2 * n + 7) = -7 * (-1 : ℝ) ^ n := by
    rw [show 2 * n + 7 = 2 * (n + 3) + 1 by ring, q_odd, pow_add]
    ring
  have e1 : φ ^ (2 * n + 7) = φ ^ 7 * u ^ 2 := by
    rw [hu, show 2 * n + 7 = 7 + n * 2 by ring, pow_add, pow_mul]
  have e2 : ψ ^ (2 * n + 7) = ψ ^ 7 * v ^ 2 := by
    rw [hv, show 2 * n + 7 = 7 + n * 2 by ring, pow_add, pow_mul]
  have h5A : 5 * A = 3 * (φ ^ 7 * u ^ 2 + ψ ^ 7 * v ^ 2) - 7 * (u * v) := by
    rw [hA, (closed_gen φ ψ hp2 hr2 hadd (2 * n + 7)).1, e1, e2, hq7, huv]
    ring
  have hkey := key_algebra u v F2 A hsF2 h5A
  have hval : A / Fn ^ 3 =
      1 / (Real.sqrt 5 * F2) * (u / F2 * (1 + u / F2) / (1 - u / F2) ^ 3) -
        1 / (Real.sqrt 5 * F2) * (v / F2 * (1 + v / F2) / (1 - v / F2) ^ 3) := by
    rw [h1x, h1y, ← hkey]
    field_simp
  rw [hfun, ← hFn, ← hA, hval]
  exact hS

end P4A295687

theorem OMA.solution : type_of% @OMA.S_oeis_a295687_c2.main := by
  intro n hn
  have h := P4A295687.hasSum_main n hn
  have hF : (Nat.fib n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr hn).ne'
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq]
  field_simp
