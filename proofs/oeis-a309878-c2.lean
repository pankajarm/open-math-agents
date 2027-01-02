import OMAStatements.S_oeis_a309878_c2

/-!
Part (i) is the former edition's statement; its proof below (the closed form of b(n) by
induction, then the recurrence and the conjugation identity) is the proof on upstream main of
proofs/oeis-a309878.lean (PR #402819, after PRs #39320, #47943 and #22033), copied with the
namespace renamed.
Part (ii) compares coefficients using the recurrence and a(0..3) = 0, 1, 2, 1.
Part (iii): b(n) = -2i(1+i)^n + (i-1)n + 2i gives a(n) = 2 Im((1+i)^n) - n; the coefficient of
x^k in sin(x) is Im(i^k)/k!, so by the binomial theorem the coefficient of x^n in sin(x) exp(x)
is Im((1+i)^n)/n!, and the coefficient of x^n in x exp(x) is n/n!. Part (iv) is the same
coefficient identity multiplied by n!.
-/

open OMA.S_oeis_a309878_c2 PowerSeries Complex

namespace A309878C2Proof


theorem bform (n : ℕ) : b n = -2*I*(1+I)^n + (-1+I)*n + 2*I := by
  induction n with
  | zero => simp [b]
  | succ n ih =>
    rw [b, ih, pow_succ]
    grind [I_sq]

theorem a_eq (n : ℕ) : a n = 2 * ((1 + I) ^ n).im - n := by
  rw [a, bform]
  simp
  ring

theorem I_pow_im_even (j : ℕ) : (I ^ (2 * j)).im = 0 := by
  rw [pow_mul, I_sq]
  rw [show ((-1 : ℂ) ^ j) = (((-1 : ℝ) ^ j : ℝ) : ℂ) by push_cast; rfl, ofReal_im]

theorem I_pow_im_odd (j : ℕ) : (I ^ (2 * j + 1)).im = (-1) ^ j := by
  rw [pow_succ, pow_mul, I_sq]
  rw [show ((-1 : ℂ) ^ j) = (((-1 : ℝ) ^ j : ℝ) : ℂ) by push_cast; rfl, mul_im, ofReal_re,
    ofReal_im]
  simp

theorem coeff_sin' (k : ℕ) : coeff k (PowerSeries.sin ℝ) = (I ^ k).im / k.factorial := by
  rw [PowerSeries.sin, coeff_mk]
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [if_pos (by simp), I_pow_im_even]; simp
  · rw [if_neg (by simp), I_pow_im_odd]
    rw [show (2 * j + 1) / 2 = j by omega]
    simp

theorem coeff_sin_exp (n : ℕ) :
    coeff n (PowerSeries.sin ℝ * PowerSeries.exp ℝ) = ((1 + I) ^ n).im / n.factorial := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one]
  rw [show (∑ m ∈ Finset.range (n + 1), I ^ m * (n.choose m : ℂ)).im =
      ∑ m ∈ Finset.range (n + 1), (I ^ m).im * (n.choose m : ℝ) by
    rw [Complex.im_sum]; congr 1; ext m
    rw [show (n.choose m : ℂ) = ((n.choose m : ℝ) : ℂ) by push_cast; rfl, mul_im, ofReal_re,
      ofReal_im]; ring]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simp at hk; omega
  rw [coeff_sin', coeff_exp]
  have hc := Nat.choose_mul_factorial_mul_factorial hk'
  have hc' : (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast hc
  simp only [map_div₀, map_one, map_natCast]
  field_simp
  rw [← hc']
  ring

theorem part_iv (n : ℕ) : a n = 2 * A009545 n - n := by
  rw [A009545, coeff_sin_exp, a_eq]
  field_simp

theorem part_iii : PowerSeries.mk (fun n => a n / (n.factorial : ℝ)) = PowerSeries.exp ℝ * (-X + 2 * PowerSeries.sin ℝ) := by
  ext n
  rw [coeff_mk, mul_add, map_add, mul_neg, map_neg, mul_comm (PowerSeries.exp ℝ) X,
    show PowerSeries.exp ℝ * (2 * PowerSeries.sin ℝ) = C (2 : ℝ) * (PowerSeries.sin ℝ * PowerSeries.exp ℝ) by rw [map_ofNat]; ring, coeff_C_mul,
    coeff_sin_exp, a_eq]
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_exp, Nat.factorial_succ]
    simp only [map_div₀, map_one, map_natCast]
    push_cast
    field_simp
    ring

theorem a_small : a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 1 := by
  simp only [a_eq]
  refine ⟨by simp, by norm_num, ?_, ?_⟩
  · rw [show (1 + I) ^ 2 = 2 * I by ring_nf; rw [I_sq]; ring]; simp; norm_num
  · rw [show (1 + I) ^ 3 = -2 + 2 * I by ring_nf; rw [show I ^ 3 = I ^ 2 * I by ring, I_sq]; ring]
    simp; norm_num

theorem part_i : (∀ n : ℕ, 3 < n → a n = 4 * a (n - 1) - 7 * a (n - 2) + 6 * a (n - 3) - 2 * a (n - 4)) ∧
      (∀ n : ℕ, ((a n : ℝ) : ℂ) =
        Complex.I * ((1 - Complex.I) ^ n - (1 + Complex.I) ^ n + Complex.I * (n : ℂ))) := by
  have h := bform
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [a, h, pow_succ]
    ring
  · intro n
    rw [a, re_eq_add_conj, h]
    simp [sub_eq_add_neg, conj_ofNat]
    grind [I_sq]

theorem part_ii : PowerSeries.mk (fun n => a n) * ((1 - X) ^ 2 * (1 - 2 * X + 2 * X ^ 2)) =
      (X * (1 - 2 * X) : PowerSeries ℝ) := by
  have e : PowerSeries.mk (fun n => a n) * ((1 - X) ^ 2 * (1 - 2 * X + 2 * X ^ 2)) =
      PowerSeries.mk (fun n => a n) - X ^ 1 * (C (4 : ℝ) * PowerSeries.mk (fun n => a n)) +
        X ^ 2 * (C (7 : ℝ) * PowerSeries.mk (fun n => a n)) -
        X ^ 3 * (C (6 : ℝ) * PowerSeries.mk (fun n => a n)) +
        X ^ 4 * (C (2 : ℝ) * PowerSeries.mk (fun n => a n)) := by
    simp only [map_ofNat]; ring
  have e2 : (X * (1 - 2 * X) : PowerSeries ℝ) = X ^ 1 - X ^ 2 * C (2 : ℝ) := by
    simp only [map_ofNat]; ring
  rw [e, e2]
  obtain ⟨h0, h1, h2, h3⟩ := a_small
  ext n
  simp only [map_add, map_sub, coeff_X_pow_mul', coeff_C_mul, coeff_mk, coeff_X_pow,
    coeff_mul_C]
  rcases n with _ | _ | _ | _ | n
  · simp [h0]
  · simp [h0, h1]
  · simp [h0, h1, h2]; norm_num
  · simp [h0, h1, h2, h3]; norm_num
  · have r := part_i.1 (n + 4) (by omega)
    simp only [show n + 4 - 1 = n + 3 by omega, show n + 4 - 2 = n + 2 by omega,
      show n + 4 - 3 = n + 1 by omega, show n + 4 - 4 = n by omega] at r
    simp only [show 1 ≤ n + 1 + 1 + 1 + 1 by omega, show 2 ≤ n + 1 + 1 + 1 + 1 by omega,
      show 3 ≤ n + 1 + 1 + 1 + 1 by omega, show 4 ≤ n + 1 + 1 + 1 + 1 by omega, if_true,
      show n + 1 + 1 + 1 + 1 - 1 = n + 3 by omega, show n + 1 + 1 + 1 + 1 - 2 = n + 2 by omega,
      show n + 1 + 1 + 1 + 1 - 3 = n + 1 by omega, show n + 1 + 1 + 1 + 1 - 4 = n by omega,
      show n + 1 + 1 + 1 + 1 ≠ 1 by omega, show n + 1 + 1 + 1 + 1 ≠ 2 by omega, if_false]
    rw [show n + 1 + 1 + 1 + 1 = n + 4 by omega]
    linarith

end A309878C2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a309878_c2.main :=
  ⟨A309878C2Proof.part_i, A309878C2Proof.part_ii, A309878C2Proof.part_iii,
    A309878C2Proof.part_iv⟩
