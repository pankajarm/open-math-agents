import OMAStatements.S_oeis_a246919_c2

/-!
Proof outline. If y is the length of a cevian for side n ≥ 1, with x^2 - y^2 - n x + n^2 = 0,
then d = 2y - (2x - n) and e = 2y + (2x - n) are positive integers with d e = 3 n^2 and
d + e = 4y. Hence 4y ≤ 3 n^2 + 1. When n is even both d and e are even, and halving gives
2y ≤ 3 (n/2)^2 + 1; when 4 divides n one can halve once more and y ≤ 3 (n/4)^2 + 1. These
bounds are attained, which gives a(2k+1) = 3k^2 + 3k + 1 for k ≥ 1, a(4j+2) = 6j^2 + 6j + 2
for j ≥ 1 and a(4j) = 3j^2 + 1 for j ≥ 2, while for n = 1, 2, 4 the only candidate is y = n,
so a(n) = 0. The denominator of the generating function is (1 - x^4)^3; the coefficient
identity is checked term by term for n ≤ 16, and for n ≥ 17 it is the vanishing third
difference of a quadratic along each residue class modulo 4, which is also the recurrence.
-/

namespace OMA.P_oeis_a246919_c2

open OMA.S_oeis_a246919_c2
open PowerSeries

/-- The two factors attached to a cevian. -/
theorem factors (n y : ℕ) (hn : 1 ≤ n) (hy : y ∈ cevians n) :
    ∃ d e : ℤ, 0 < d ∧ 0 < e ∧ d * e = 3 * (n : ℤ) ^ 2 ∧ d + e = 4 * (y : ℤ) := by
  obtain ⟨-, x, hx⟩ := hy
  have hprod : (2 * (y : ℤ) - (2 * x - n)) * (2 * y + (2 * x - n)) = 3 * (n : ℤ) ^ 2 := by
    linear_combination (-4) * hx
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have h3 : 0 < 3 * (n : ℤ) ^ 2 := by positivity
  have hy0 : (0 : ℤ) ≤ y := by positivity
  have hd : 0 < 2 * (y : ℤ) - (2 * x - n) := by
    by_contra hd
    have h1 : 2 * (y : ℤ) - (2 * x - n) ≤ 0 := by linarith
    have h2 : 0 ≤ 2 * (y : ℤ) + (2 * x - n) := by linarith
    have := mul_nonpos_of_nonpos_of_nonneg h1 h2
    linarith
  have he : 0 < 2 * (y : ℤ) + (2 * x - n) := by
    by_contra he
    have h1 : 2 * (y : ℤ) + (2 * x - n) ≤ 0 := by linarith
    have := mul_nonpos_of_nonneg_of_nonpos hd.le h1
    linarith
  exact ⟨_, _, hd, he, hprod, by ring⟩

/-- Halving both factors when the product is a multiple of 4 and the sum is even. -/
theorem halve (d e N s : ℤ) (hd : 0 < d) (he : 0 < e) (hp : d * e = 4 * N) (hs : d + e = 2 * s) :
    ∃ d' e' : ℤ, 0 < d' ∧ 0 < e' ∧ d' * e' = N ∧ d' + e' = s := by
  have h2 : (2 : ℤ) ∣ d * e := ⟨2 * N, by rw [hp]; ring⟩
  have hde : (2 : ℤ) ∣ d ∧ (2 : ℤ) ∣ e := by
    rcases Int.prime_two.dvd_or_dvd h2 with h | h
    · exact ⟨h, by omega⟩
    · exact ⟨by omega, h⟩
  obtain ⟨⟨d', rfl⟩, ⟨e', rfl⟩⟩ := hde
  refine ⟨d', e', by omega, by omega, ?_, by omega⟩
  have : 4 * (d' * e') = 4 * N := by rw [← hp]; ring
  linarith

theorem upper (d e N s : ℤ) (hd : 0 < d) (he : 0 < e) (hp : d * e = N) (hs : d + e = s) :
    s ≤ N + 1 := by
  have := mul_nonneg (show (0 : ℤ) ≤ d - 1 by linarith) (show (0 : ℤ) ≤ e - 1 by linarith)
  nlinarith

theorem lower (d e N s : ℤ) (hp : d * e = N) (hs : d + e = s) : 4 * N ≤ s ^ 2 := by
  have := sq_nonneg (d - e)
  rw [← hp, ← hs]
  nlinarith

theorem a_odd (k : ℕ) (hk : 1 ≤ k) : a (2 * k + 1) = 3 * k ^ 2 + 3 * k + 1 := by
  unfold a
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨?_, 3 * (k : ℤ) ^ 2 + 4 * k + 1, ?_⟩
    · nlinarith
    · push_cast
      ring
  · intro y hy
    obtain ⟨d, e, hd, he, hp, hs⟩ := factors _ y (by omega) hy
    have h := upper d e _ _ hd he hp hs
    push_cast at h
    have : 4 * (y : ℤ) ≤ 4 * (3 * (k : ℤ) ^ 2 + 3 * k + 1) := by nlinarith
    have : (y : ℤ) ≤ 3 * (k : ℤ) ^ 2 + 3 * k + 1 := by linarith
    exact_mod_cast this

theorem a_two (j : ℕ) (hj : 1 ≤ j) : a (4 * j + 2) = 6 * j ^ 2 + 6 * j + 2 := by
  unfold a
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨?_, 6 * (j : ℤ) ^ 2 + 8 * j + 2, ?_⟩
    · nlinarith
    · push_cast
      ring
  · intro y hy
    obtain ⟨d, e, hd, he, hp, hs⟩ := factors _ y (by omega) hy
    obtain ⟨d', e', hd', he', hp', hs'⟩ :=
      halve d e (3 * (2 * (j : ℤ) + 1) ^ 2) (2 * y) hd he (by rw [hp]; push_cast; ring)
        (by rw [hs]; ring)
    have h := upper d' e' _ _ hd' he' hp' hs'
    have : 2 * (y : ℤ) ≤ 2 * (6 * (j : ℤ) ^ 2 + 6 * j + 2) := by nlinarith
    have : (y : ℤ) ≤ 6 * (j : ℤ) ^ 2 + 6 * j + 2 := by linarith
    exact_mod_cast this

/-- The bound for sides divisible by 4, with the lower bound used for n = 4. -/
theorem four_bounds (j y : ℕ) (hj : 1 ≤ j) (hy : y ∈ cevians (4 * j)) :
    (y : ℤ) ≤ 3 * (j : ℤ) ^ 2 + 1 ∧ 12 * (j : ℤ) ^ 2 ≤ (y : ℤ) ^ 2 := by
  obtain ⟨d, e, hd, he, hp, hs⟩ := factors _ y (by omega) hy
  obtain ⟨d', e', hd', he', hp', hs'⟩ :=
    halve d e (4 * (3 * (j : ℤ) ^ 2)) (2 * y) hd he (by rw [hp]; push_cast; ring)
      (by rw [hs]; ring)
  obtain ⟨d2, e2, hd2, he2, hp2, hs2⟩ := halve d' e' (3 * (j : ℤ) ^ 2) y hd' he' hp' hs'
  exact ⟨upper d2 e2 _ _ hd2 he2 hp2 hs2, by have := lower d2 e2 _ _ hp2 hs2; linarith⟩

theorem a_four (j : ℕ) (hj : 2 ≤ j) : a (4 * j) = 3 * j ^ 2 + 1 := by
  unfold a
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨?_, 3 * (j : ℤ) ^ 2 + 2 * j - 1, ?_⟩
    · nlinarith
    · push_cast
      ring
  · intro y hy
    have h := (four_bounds j y (by omega) hy).1
    exact_mod_cast h

theorem empty_sup (n : ℕ) (h : ∀ y, y ∈ cevians n → False) : a n = 0 := by
  unfold a
  have : cevians n = ∅ := Set.eq_empty_iff_forall_notMem.mpr h
  rw [this]
  simp

theorem a_1 : a 1 = 0 := by
  apply empty_sup
  intro y hy
  obtain ⟨d, e, hd, he, hp, hs⟩ := factors _ y (le_refl 1) hy
  have h1 := upper d e _ _ hd he hp hs
  have h2 := lower d e _ _ hp hs
  have hne : y ≠ 1 := hy.1
  norm_num at h1 h2
  have hy1 : y ≤ 1 := by omega
  interval_cases y
  · norm_num at h2
  · exact hne rfl

theorem a_2 : a 2 = 0 := by
  apply empty_sup
  intro y hy
  obtain ⟨d, e, hd, he, hp, hs⟩ := factors _ y (by norm_num) hy
  obtain ⟨d', e', hd', he', hp', hs'⟩ :=
    halve d e 3 (2 * y) hd he (by rw [hp]; norm_num) (by rw [hs]; ring)
  have h1 := upper d' e' _ _ hd' he' hp' hs'
  have h2 := lower d' e' _ _ hp' hs'
  have hne : y ≠ 2 := hy.1
  norm_num at h1 h2
  have hy1 : y ≤ 2 := by omega
  interval_cases y
  · norm_num at h2
  · norm_num at h2
  · exact hne rfl

theorem a_4 : a 4 = 0 := by
  apply empty_sup
  intro y hy
  have hne : y ≠ 4 := hy.1
  obtain ⟨h1, h2⟩ := four_bounds 1 y (le_refl 1) hy
  norm_num at h1 h2
  have hy1 : y ≤ 4 := by omega
  interval_cases y <;> first | (exact hne rfl) | (norm_num at h2)

/-- The coefficient of x^n in a series times (1 - x^4)^3. -/
theorem coeff_lhs (f : ℕ → ℤ) (n : ℕ) :
    coeff n (mk f * ((1 - X) ^ 3 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 3)) =
      f n - 3 * (if 4 ≤ n then f (n - 4) else 0) + 3 * (if 8 ≤ n then f (n - 8) else 0) -
        (if 12 ≤ n then f (n - 12) else 0) := by
  have hD : ((1 - X) ^ 3 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 3 : PowerSeries ℤ) =
      1 - C 3 * X ^ 4 + C 3 * X ^ 8 - X ^ 12 := by
    simp only [map_ofNat]
    ring
  rw [hD]
  have e : mk f * (1 - C 3 * X ^ 4 + C 3 * X ^ 8 - X ^ 12) =
      mk f - C 3 * (mk f * X ^ 4) + C 3 * (mk f * X ^ 8) - mk f * X ^ 12 := by ring
  rw [e]
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk]

theorem coeff_rhs (n : ℕ) :
    coeff n (X ^ 3 * (7 + 19 * X ^ 2 + 14 * X ^ 3 + 16 * X ^ 4 + 13 * X ^ 5 + 4 * X ^ 6 - 4 * X ^ 7 +
        X ^ 8 - 11 * X ^ 9 + X ^ 10 + 2 * X ^ 11 + 4 * X ^ 13) : PowerSeries ℤ) =
      (if n = 3 then 7 else 0) + (if n = 5 then 19 else 0) + (if n = 6 then 14 else 0) +
      (if n = 7 then 16 else 0) + (if n = 8 then 13 else 0) + (if n = 9 then 4 else 0) -
      (if n = 10 then 4 else 0) + (if n = 11 then 1 else 0) - (if n = 12 then 11 else 0) +
      (if n = 13 then 1 else 0) + (if n = 14 then 2 else 0) + (if n = 16 then 4 else 0) := by
  have hN : (X ^ 3 * (7 + 19 * X ^ 2 + 14 * X ^ 3 + 16 * X ^ 4 + 13 * X ^ 5 + 4 * X ^ 6 - 4 * X ^ 7 +
        X ^ 8 - 11 * X ^ 9 + X ^ 10 + 2 * X ^ 11 + 4 * X ^ 13) : PowerSeries ℤ) =
      C 7 * X ^ 3 + C 19 * X ^ 5 + C 14 * X ^ 6 + C 16 * X ^ 7 + C 13 * X ^ 8 + C 4 * X ^ 9 -
        C 4 * X ^ 10 + X ^ 11 - C 11 * X ^ 12 + X ^ 13 + C 2 * X ^ 14 + C 4 * X ^ 16 := by
    simp only [map_ofNat]
    ring
  rw [hN]
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow]
  simp only [mul_ite, mul_one, mul_zero]

/-- The values of a in a residue class, in the form used for n ≥ 17. -/
theorem r0 (p : ℕ) (hp : 2 ≤ p) : (a (4 * p) : ℤ) = 3 * (p : ℤ) ^ 2 + 1 := by
  rw [a_four p hp]; push_cast; ring

theorem r1 (p : ℕ) (hp : 1 ≤ p) : (a (4 * p + 1) : ℤ) = 12 * (p : ℤ) ^ 2 + 6 * p + 1 := by
  rw [show 4 * p + 1 = 2 * (2 * p) + 1 by ring, a_odd (2 * p) (by omega)]; push_cast; ring

theorem r2 (p : ℕ) (hp : 1 ≤ p) : (a (4 * p + 2) : ℤ) = 6 * (p : ℤ) ^ 2 + 6 * p + 2 := by
  rw [a_two p hp]; push_cast; ring

theorem r3 (p : ℕ) : (a (4 * p + 3) : ℤ) = 12 * (p : ℤ) ^ 2 + 18 * p + 7 := by
  rw [show 4 * p + 3 = 2 * (2 * p + 1) + 1 by ring, a_odd (2 * p + 1) (by omega)]; push_cast; ring

/-- The recurrence, in shifted form. -/
theorem rec (m : ℕ) (hm : 5 ≤ m) :
    (a (m + 12) : ℤ) = 3 * a (m + 8) - 3 * a (m + 4) + a m := by
  obtain ⟨p, hp | hp | hp | hp⟩ : ∃ p, m = 4 * p ∨ m = 4 * p + 1 ∨ m = 4 * p + 2 ∨ m = 4 * p + 3 :=
    ⟨m / 4, by omega⟩
  · subst hp
    rw [show 4 * p + 12 = 4 * (p + 3) by ring, show 4 * p + 8 = 4 * (p + 2) by ring,
      show 4 * p + 4 = 4 * (p + 1) by ring, r0 _ (by omega), r0 _ (by omega), r0 _ (by omega),
      r0 _ (by omega)]
    push_cast; ring
  · subst hp
    rw [show 4 * p + 1 + 12 = 4 * (p + 3) + 1 by ring, show 4 * p + 1 + 8 = 4 * (p + 2) + 1 by ring,
      show 4 * p + 1 + 4 = 4 * (p + 1) + 1 by ring, r1 _ (by omega), r1 _ (by omega),
      r1 _ (by omega), r1 _ (by omega)]
    push_cast; ring
  · subst hp
    rw [show 4 * p + 2 + 12 = 4 * (p + 3) + 2 by ring, show 4 * p + 2 + 8 = 4 * (p + 2) + 2 by ring,
      show 4 * p + 2 + 4 = 4 * (p + 1) + 2 by ring, r2 _ (by omega), r2 _ (by omega),
      r2 _ (by omega), r2 _ (by omega)]
    push_cast; ring
  · subst hp
    rw [show 4 * p + 3 + 12 = 4 * (p + 3) + 3 by ring, show 4 * p + 3 + 8 = 4 * (p + 2) + 3 by ring,
      show 4 * p + 3 + 4 = 4 * (p + 1) + 3 by ring, r3, r3, r3, r3]
    push_cast; ring

theorem a_3 : a 3 = 7 := a_odd 1 (le_refl 1)
theorem a_5 : a 5 = 19 := a_odd 2 (by norm_num)
theorem a_6 : a 6 = 14 := a_two 1 (le_refl 1)
theorem a_7 : a 7 = 37 := a_odd 3 (by norm_num)
theorem a_8 : a 8 = 13 := a_four 2 (le_refl 2)
theorem a_9 : a 9 = 61 := a_odd 4 (by norm_num)
theorem a_10 : a 10 = 38 := a_two 2 (by norm_num)
theorem a_11 : a 11 = 91 := a_odd 5 (by norm_num)
theorem a_12 : a 12 = 28 := a_four 3 (by norm_num)
theorem a_13 : a 13 = 127 := a_odd 6 (by norm_num)
theorem a_14 : a 14 = 74 := a_two 3 (by norm_num)
theorem a_15 : a 15 = 169 := a_odd 7 (by norm_num)
theorem a_16 : a 16 = 49 := a_four 4 (by norm_num)

theorem main' :
    (∀ n : ℕ, 16 < n → (a n : ℤ) = 3 * a (n - 4) - 3 * a (n - 8) + a (n - 12)) ∧
    mk (fun n => if n = 0 then 0 else (a n : ℤ)) * ((1 - X) ^ 3 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 3) =
      (X ^ 3 * (7 + 19 * X ^ 2 + 14 * X ^ 3 + 16 * X ^ 4 + 13 * X ^ 5 + 4 * X ^ 6 - 4 * X ^ 7 +
        X ^ 8 - 11 * X ^ 9 + X ^ 10 + 2 * X ^ 11 + 4 * X ^ 13) : PowerSeries ℤ) := by
  have hrec : ∀ n : ℕ, 16 < n → (a n : ℤ) = 3 * a (n - 4) - 3 * a (n - 8) + a (n - 12) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    rw [show m + 12 - 4 = m + 8 by omega, show m + 12 - 8 = m + 4 by omega,
      show m + 12 - 12 = m by omega]
    exact rec m (by omega)
  refine ⟨hrec, ?_⟩
  ext n
  rw [coeff_lhs, coeff_rhs]
  rcases Nat.lt_or_ge n 17 with h | h
  · interval_cases n <;>
      simp [a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9, a_10, a_11, a_12, a_13, a_14, a_15, a_16]
  · have h1 := hrec n (by omega)
    have c1 : 4 ≤ n := by omega
    have c2 : 8 ≤ n := by omega
    have c3 : 12 ≤ n := by omega
    have z0 : ¬ n = 0 := by omega
    have z1 : ¬ n - 4 = 0 := by omega
    have z2 : ¬ n - 8 = 0 := by omega
    have z3 : ¬ n - 12 = 0 := by omega
    have e3 : ¬ n = 3 := by omega
    have e5 : ¬ n = 5 := by omega
    have e6 : ¬ n = 6 := by omega
    have e7 : ¬ n = 7 := by omega
    have e8 : ¬ n = 8 := by omega
    have e9 : ¬ n = 9 := by omega
    have e10 : ¬ n = 10 := by omega
    have e11 : ¬ n = 11 := by omega
    have e12 : ¬ n = 12 := by omega
    have e13 : ¬ n = 13 := by omega
    have e14 : ¬ n = 14 := by omega
    have e16 : ¬ n = 16 := by omega
    simp only [if_pos c1, if_pos c2, if_pos c3, if_neg z0, if_neg z1, if_neg z2, if_neg z3,
      if_neg e3, if_neg e5, if_neg e6, if_neg e7, if_neg e8, if_neg e9, if_neg e10, if_neg e11, if_neg e12, if_neg e13, if_neg e14, if_neg e16]
    rw [h1]
    ring

end OMA.P_oeis_a246919_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a246919_c2.main := OMA.P_oeis_a246919_c2.main'
