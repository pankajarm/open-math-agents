import OMAStatements.S_oeis_a102879_c2

/-!
Proof of `OMA.S_oeis_a102879_c2.main` (OEIS A102879).

Credits:
- Section 1 (Part (i), ODE proof of Mathar's P-recurrence from the algebraic g.f. equation)
  adapts the proof of `OMA.S_oeis_a102879.main` first solved by @ivillar (PR #33572) and shortened
  on main by @kristianstoyl (PR #58931), @jacksundaynature (PR #131436), @czm111111 (PR #379079),
  and @Cameron-Lyons (current proof on main, blob 52913514534d).
- Sections 2-4 (central binomial generating function `(1 - 4X) * F^2 = 1`, inverse powers of
  `1 + X^2`, exact Chebyshev transform generating function identity for `gf102879`, and Parts
  (ii) and (iii)): @pankajarm.
-/

namespace OMA.S_oeis_a102879_c2.Proof

open OMA.S_oeis_a102879_c2 PowerSeries

/-! ### Section 1: Part (i) — Parent ODE proof of Mathar's recurrence -/

private theorem part1_parent :
    ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X + 2 * X ^ 2 - 4 * X ^ 3 + X ^ 4 →
      coeff 0 S = 1 →
      S * G = 1 - X ^ 2 →
      ∀ n : ℕ, 4 ≤ n →
        (-3 * (n : ℚ) + (n : ℚ) ^ 2) * coeff n G + (-6 + 14 * (n : ℚ) - 4 * (n : ℚ) ^ 2) * coeff (n - 1) G +
          (4 - 8 * (n : ℚ) + 2 * (n : ℚ) ^ 2) * coeff (n - 2) G + (-14 + 18 * (n : ℚ) - 4 * (n : ℚ) ^ 2) * coeff (n - 3) G +
          (4 - 5 * (n : ℚ) + (n : ℚ) ^ 2) * coeff (n - 4) G = 0 := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.mp hn
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) h2
  simp [← map_ofNat C] at e1 e2
  simp only [map_ofNat] at e1 e2
  have h : d⁄dX ℚ G * (-2 + 8 * X - 2 * X ^ 2 + 2 * X ^ 4 - 8 * X ^ 5 + 2 * X ^ 6) +
      G * (4 - 8 * X + 24 * X ^ 2 - 8 * X ^ 3 + 4 * X ^ 4) = 0 := by
    linear_combination (1 - X ^ 2) * (G * e1 - 2 * S * e2 + 2 * (d⁄dX ℚ G) * h1) +
      4 * X * (G * h1 - S * h2)
  have d1 := congrArg (d⁄dX ℚ) h
  simp [← map_ofNat C] at d1
  simp only [map_ofNat] at d1
  have ode : d⁄dX ℚ (d⁄dX ℚ G) * (X - 4 * X ^ 2 + 2 * X ^ 3 - 4 * X ^ 4 + X ^ 5) +
      d⁄dX ℚ G * (-2 + 2 * X + 2 * X ^ 2 - 10 * X ^ 3 + 4 * X ^ 4) +
      G * (4 - 4 * X + 4 * X ^ 2) = 0 := by
    apply mul_left_cancel₀ (show (-2 + 2 * X ^ 2 : ℚ⟦X⟧) ≠ 0 from fun e => by
      simpa [← map_ofNat C] using congrArg constantCoeff e)
    linear_combination X * d1 - 2 * h
  have h := congrArg (coeff (m + 3)) ode
  rcases m with _ | _ | m <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative,
      ← map_ofNat C] at h ⊢ <;>
    linarith

/-! ### Section 2: Central binomial generating function `(1 - 4X) * F^2 = 1` -/

private noncomputable def centralGF : ℚ⟦X⟧ :=
  PowerSeries.mk fun m => (Nat.choose (2 * m) m : ℚ)

private lemma succ_mul_choose (a b : ℕ) :
    (a + 1) * Nat.choose a b = (b + 1) * Nat.choose (a + 1) (b + 1) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (show 1 < k + 2 by omega)]
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      have h0 : Nat.choose (a + 1) (b + 1) = Nat.choose a b + Nat.choose a (b + 1) :=
        Nat.choose_succ_succ a b
      have h1 := ih b
      have h2 := ih (b + 1)
      rw [Nat.choose_succ_succ (a + 1) (b + 1)]
      calc (a + 1 + 1) * Nat.choose (a + 1) (b + 1)
          = (a + 1) * (Nat.choose a b + Nat.choose a (b + 1)) + Nat.choose (a + 1) (b + 1) := by
              rw [← h0]; ring
        _ = (a + 1) * Nat.choose a b + (a + 1) * Nat.choose a (b + 1) +
              Nat.choose (a + 1) (b + 1) := by ring
        _ = (b + 1) * Nat.choose (a + 1) (b + 1) + (b + 1 + 1) * Nat.choose (a + 1) (b + 1 + 1) +
              Nat.choose (a + 1) (b + 1) := by rw [h1, h2]
        _ = (b + 1 + 1) * (Nat.choose (a + 1) (b + 1) + Nat.choose (a + 1) (b + 1 + 1)) := by ring

private lemma central_choose_step (m : ℕ) :
    (m + 1) * Nat.choose (2 * m + 2) (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
  have h1 := succ_mul_choose (2 * m + 1) m
  have h2 := succ_mul_choose (2 * m) m
  have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    simpa [show 2 * m + 1 - m = m + 1 by omega] using this
  rw [hsym] at h2
  have h3 : (m + 1) * ((m + 1) * Nat.choose (2 * m + 2) (m + 1)) =
      (m + 1) * (2 * (2 * m + 1) * Nat.choose (2 * m) m) := by
    calc (m + 1) * ((m + 1) * Nat.choose (2 * m + 2) (m + 1))
        = (m + 1) * ((2 * m + 2) * Nat.choose (2 * m + 1) m) := by rw [← h1]
      _ = (2 * m + 2) * ((m + 1) * Nat.choose (2 * m + 1) m) := by ring
      _ = (2 * m + 2) * ((2 * m + 1) * Nat.choose (2 * m) m) := by rw [← h2]
      _ = (m + 1) * (2 * (2 * m + 1) * Nat.choose (2 * m) m) := by ring
  exact Nat.mul_left_cancel (Nat.succ_pos m) h3

private lemma centralGF_ode : (1 - 4 * X) * (d⁄dX ℚ centralGF) = 2 * centralGF := by
  ext m
  rw [sub_mul, one_mul, map_sub, mul_assoc, ← map_ofNat C 4, ← map_ofNat C 2,
    coeff_C_mul, coeff_C_mul]
  rw [show coeff m (X * d⁄dX ℚ centralGF) =
      if m = 0 then 0 else coeff (m - 1) (d⁄dX ℚ centralGF) by
    cases m with
    | zero => simp
    | succ k => simp [coeff_succ_X_mul]]
  cases m with
  | zero =>
    simp [centralGF, coeff_derivative]
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, coeff_derivative,
      centralGF, coeff_mk]
    have hstep : ((k + 1 : ℕ) : ℚ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) =
        2 * (2 * (k : ℚ) + 1) * (Nat.choose (2 * k) k : ℚ) := by
      have := congrArg (Nat.cast (R := ℚ)) (central_choose_step k)
      push_cast at this
      simpa [mul_add] using this
    have hstep2 : ((k + 1 + 1 : ℕ) : ℚ) * (Nat.choose (2 * (k + 1) + 2) (k + 1 + 1) : ℚ) =
        2 * (2 * ((k + 1 : ℕ) : ℚ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) := by
      have := congrArg (Nat.cast (R := ℚ)) (central_choose_step (k + 1))
      push_cast at this
      simpa [mul_add] using this
    have h1 : (Nat.choose (2 * (k + 1 + 1)) (k + 1 + 1) : ℚ) * ((k + 1 : ℕ) + 1 : ℚ) =
        2 * (2 * ((k + 1 : ℕ) : ℚ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) := by
      have heq : 2 * (k + 1 + 1) = 2 * (k + 1) + 2 := by omega
      rw [heq]
      push_cast at hstep2 ⊢
      linarith
    push_cast at h1 ⊢
    linarith

private lemma eq_one_of_deriv_eq_zero {H : ℚ⟦X⟧} (hd : d⁄dX ℚ H = 0) (h0 : coeff 0 H = 1) :
    H = 1 := by
  ext n
  cases n with
  | zero => simpa using h0
  | succ k =>
    have hk := congrArg (coeff k) hd
    rw [coeff_derivative, map_zero] at hk
    have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hz : coeff (k + 1) H = 0 := (mul_eq_zero.mp hk).resolve_right hne
    simpa [coeff_one] using hz

private lemma centralGF_sq : (1 - 4 * X) * centralGF ^ 2 = 1 := by
  apply eq_one_of_deriv_eq_zero
  · have hd : d⁄dX ℚ ((1 - 4 * X) * centralGF ^ 2) =
        2 * centralGF * ((1 - 4 * X) * d⁄dX ℚ centralGF - 2 * centralGF) := by
      have h1 : d⁄dX ℚ (1 - 4 * X : ℚ⟦X⟧) = -4 := by
        simp [← map_ofNat C]
      have h2 : d⁄dX ℚ (centralGF ^ 2) = 2 * centralGF * d⁄dX ℚ centralGF := by
        rw [sq, Derivation.leibniz]
        simp only [smul_eq_mul]
        ring
      rw [Derivation.leibniz, h1, h2]
      simp only [smul_eq_mul]
      ring
    rw [hd, centralGF_ode, sub_self, mul_zero]
  · simp [centralGF, ← map_ofNat C]

/-! ### Section 3: Inverse powers of `1 + X^2` and Chebyshev transform generating function -/

private noncomputable def invPow (m : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n =>
    if n % 2 = 0 then (-1 : ℚ) ^ (n / 2) * (Nat.choose (m + n / 2) (n / 2) : ℚ) else 0

private lemma coeff_X_pow_mul (m : ℕ) (f : ℚ⟦X⟧) (r : ℕ) :
    coeff r (X ^ m * f) = if m ≤ r then coeff (r - m) f else 0 := by
  induction m generalizing r with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_assoc]
    cases r with
    | zero => simp
    | succ s =>
      rw [coeff_succ_X_mul, ih s]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

private lemma coeff_X_sq_mul (f : ℚ⟦X⟧) (n : ℕ) :
    coeff n (X ^ 2 * f) = if n < 2 then 0 else coeff (n - 2) f := by
  rw [coeff_X_pow_mul]
  by_cases h : n < 2
  · have h' : ¬ (2 ≤ n) := by omega
    simp [h, h']
  · have h' : 2 ≤ n := by omega
    simp [h, h']

private lemma invPow_zero_mul : (1 + X ^ 2) * invPow 0 = 1 := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_X_sq_mul]
  rcases n with _ | _ | k
  · simp [invPow]
  · simp [invPow]
  · have hsub : k + 1 + 1 - 2 = k := by omega
    simp only [show ¬ (k + 1 + 1 < 2) by omega, ite_false, hsub, invPow, coeff_mk,
      coeff_one, show k + 1 + 1 ≠ 0 by omega]
    by_cases he : k % 2 = 0
    · have he2 : (k + 1 + 1) % 2 = 0 := by omega
      have hd : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
      simp only [he, he2, ite_true, hd, zero_add, Nat.choose_self, Nat.cast_one, mul_one, pow_succ]
      ring
    · have he2 : (k + 1 + 1) % 2 ≠ 0 := by omega
      simp [he, he2]

private lemma invPow_succ_mul (m : ℕ) : (1 + X ^ 2) * invPow (m + 1) = invPow m := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_X_sq_mul]
  rcases n with _ | _ | k
  · simp [invPow]
  · simp [invPow]
  · have hsub : k + 1 + 1 - 2 = k := by omega
    simp only [show ¬ (k + 1 + 1 < 2) by omega, ite_false, hsub, invPow, coeff_mk]
    by_cases he : k % 2 = 0
    · have he2 : (k + 1 + 1) % 2 = 0 := by omega
      have hd : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
      simp only [he, he2, ite_true, hd]
      have hpas : Nat.choose (m + 1 + (k / 2 + 1)) (k / 2 + 1) =
          Nat.choose (m + 1 + k / 2) (k / 2) + Nat.choose (m + 1 + k / 2) (k / 2 + 1) := by
        rw [show m + 1 + (k / 2 + 1) = (m + 1 + k / 2) + 1 by omega]
        exact Nat.choose_succ_succ (m + 1 + k / 2) (k / 2)
      have hcast : (Nat.choose (m + 1 + (k / 2 + 1)) (k / 2 + 1) : ℚ) =
          (Nat.choose (m + 1 + k / 2) (k / 2) : ℚ) +
            (Nat.choose (m + (k / 2 + 1)) (k / 2 + 1) : ℚ) := by
        rw [hpas, show m + 1 + k / 2 = m + (k / 2 + 1) by omega]
        push_cast
        ring
      rw [hcast, pow_succ]
      ring
    · have he2 : (k + 1 + 1) % 2 ≠ 0 := by omega
      simp [he, he2]

private lemma invPow_eq (m : ℕ) : invPow m = (invPow 0) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hmul : (1 + X ^ 2) * invPow (k + 1) = (1 + X ^ 2) * (invPow 0) ^ (k + 2) := by
      calc (1 + X ^ 2) * invPow (k + 1)
          = invPow k := invPow_succ_mul k
        _ = (invPow 0) ^ (k + 1) := ih
        _ = ((1 + X ^ 2) * invPow 0) * (invPow 0) ^ (k + 1) := by rw [invPow_zero_mul, one_mul]
        _ = (1 + X ^ 2) * (invPow 0) ^ (k + 2) := by rw [pow_succ']; ring
    have h := congrArg (fun p : ℚ⟦X⟧ => invPow 0 * p) hmul
    have hinv : invPow 0 * (1 + X ^ 2) = 1 := by rw [mul_comm]; exact invPow_zero_mul
    simpa [← mul_assoc, hinv] using h

private lemma coeff_chebyshev_basis (m n : ℕ) (hn : 1 ≤ n) :
    coeff n ((1 - X ^ 2) * X ^ m * invPow m) =
      if m ≤ n ∧ (n - m) % 2 = 0 then
        let k := (n - m) / 2
        (n : ℚ) * (-1 : ℚ) ^ k * (Nat.choose (n - k) k : ℚ) / ((n - k : ℕ) : ℚ)
      else 0 := by
  have hre : (1 - X ^ 2) * X ^ m * invPow m = X ^ m * ((1 - X ^ 2) * invPow m) := by ring
  rw [hre, coeff_X_pow_mul]
  by_cases hmn : m ≤ n
  · simp only [hmn, true_and, ite_true]
    rw [sub_mul, one_mul, map_sub, coeff_X_sq_mul]
    by_cases he : (n - m) % 2 = 0
    · simp only [he, ite_true]
      rcases hk : (n - m) / 2 with _ | j
      · have hnm0 : n - m = 0 := by omega
        have hmn_eq : m = n := by omega
        simp only [hnm0, show (0 : ℕ) < 2 by omega, ite_true, sub_zero, invPow, coeff_mk,
          Nat.zero_mod, Nat.zero_div, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
          Nat.sub_zero]
        have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        field_simp [hn0]
      · have hge2 : ¬ (n - m < 2) := by omega
        have he2 : (n - m - 2) % 2 = 0 := by omega
        have hd2 : (n - m - 2) / 2 = j := by omega
        have hnk : m + (j + 1) = n - (j + 1) := by omega
        simp only [hge2, ite_false, invPow, coeff_mk, he, he2, ite_true, hk, hd2]
        have hnk_pos : (n - (j + 1) : ℕ) ≠ 0 := by omega
        have hnk_q : ((n - (j + 1) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hnk_pos
        have hchoose_id : (j + 1) * Nat.choose (n - (j + 1)) (j + 1) =
            (n - (j + 1)) * Nat.choose (m + j) j := by
          have h1 := succ_mul_choose (m + j) j
          have hm1 : m + j + 1 = n - (j + 1) := by omega
          rw [hm1] at h1
          linarith
        have hchoose_q : ((j + 1 : ℕ) : ℚ) * (Nat.choose (n - (j + 1)) (j + 1) : ℚ) =
            ((n - (j + 1) : ℕ) : ℚ) * (Nat.choose (m + j) j : ℚ) := by
          exact_mod_cast hchoose_id
        have hn_cast : (n : ℚ) = ((n - (j + 1) : ℕ) : ℚ) + ((j + 1 : ℕ) : ℚ) := by
          have : n = (n - (j + 1)) + (j + 1) := by omega
          exact_mod_cast this
        rw [hnk, pow_succ, eq_div_iff hnk_q]
        linear_combination (-1 : ℚ) ^ j * hchoose_q +
          (-1 : ℚ) ^ j * (Nat.choose (n - (j + 1)) (j + 1) : ℚ) * hn_cast
    · simp only [he, ite_false]
      by_cases hlt : n - m < 2
      · simp [hlt, invPow, he]
      · have he2 : (n - m - 2) % 2 ≠ 0 := by omega
        simp [hlt, invPow, he, he2]
  · simp [hmn]

private lemma split_trunc (f : ℚ⟦X⟧) (n : ℕ) :
    ∃ R : ℚ⟦X⟧, f = (∑ m ∈ Finset.range (n + 1), C (coeff m f) * X ^ m) + X ^ (n + 1) * R := by
  refine ⟨PowerSeries.mk fun k => coeff (n + 1 + k) f, ?_⟩
  ext r
  rw [map_add, map_sum, coeff_X_pow_mul]
  by_cases hr : r ≤ n
  · have hlt : ¬ (n + 1 ≤ r) := by omega
    simp only [hlt, ite_false, add_zero]
    rw [Finset.sum_eq_single r]
    · simp
    · intro m _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · have hge : n + 1 ≤ r := by omega
    simp only [hge, ite_true, coeff_mk, show n + 1 + (r - (n + 1)) = r by omega]
    have hsum0 : (∑ m ∈ Finset.range (n + 1), coeff r (C (coeff m f) * X ^ m)) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hne : r ≠ m := by have := Finset.mem_range.mp hm; omega
      simp [hne]
    rw [hsum0, zero_add]

private lemma hasSubst_v : HasSubst (X * invPow 0 : ℚ⟦X⟧) := by
  apply HasSubst.of_constantCoeff_zero
  change constantCoeff (X * invPow 0) = 0
  rw [map_mul, constantCoeff_X, zero_mul]

private lemma substAlgHom_eq {v : ℚ⟦X⟧} (hv : HasSubst v) (f : ℚ⟦X⟧) :
    PowerSeries.substAlgHom hv f = PowerSeries.subst v f :=
  congrFun (PowerSeries.coe_substAlgHom hv) f

private lemma gf102879_eq_subst :
    let v : ℚ⟦X⟧ := X * invPow 0
    gf102879 = (1 - X ^ 2) * invPow 0 * PowerSeries.subst v centralGF := by
  intro v
  have hv : HasSubst v := hasSubst_v
  ext n
  obtain ⟨R, hR⟩ := split_trunc centralGF n
  have hsub : PowerSeries.subst v centralGF =
      (∑ m ∈ Finset.range (n + 1), C (coeff m centralGF) * v ^ m) +
        X ^ (n + 1) * ((invPow 0) ^ (n + 1) * PowerSeries.subst v R) := by
    have h1 := congrArg (PowerSeries.substAlgHom hv) hR
    simp only [map_add, map_sum, map_mul, map_pow, substAlgHom_eq,
      PowerSeries.subst_C, PowerSeries.subst_X hv] at h1
    have hvpow : v ^ (n + 1) = X ^ (n + 1) * (invPow 0) ^ (n + 1) := by
      simp only [v, mul_pow]
    rw [hvpow, mul_assoc] at h1
    exact h1
  have hXpow0 : ∀ (g : ℚ⟦X⟧), coeff n (X ^ (n + 1) * g) = 0 := by
    intro g
    have haux : ∀ (d s : ℕ) (h : ℚ⟦X⟧), s < d → coeff s (X ^ d * h) = 0 := by
      intro d
      induction d with
      | zero => intro s _ hs; omega
      | succ d ih =>
        intro s h hs
        rw [pow_succ', mul_assoc]
        cases s with
        | zero => simp
        | succ s => rw [coeff_succ_X_mul]; exact ih s h (by omega)
    exact haux (n + 1) n g (Nat.lt_succ_self n)
  have hprod : (1 - X ^ 2) * invPow 0 * PowerSeries.subst v centralGF =
      (∑ m ∈ Finset.range (n + 1), C (coeff m centralGF) * ((1 - X ^ 2) * X ^ m * invPow m)) +
        X ^ (n + 1) * ((1 - X ^ 2) * invPow 0 * ((invPow 0) ^ (n + 1) * PowerSeries.subst v R)) := by
    rw [hsub, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [invPow_eq m]
      simp only [v, mul_pow]
      ring
    · ring
  rw [hprod, map_add, hXpow0, add_zero, map_sum]
  simp only [coeff_C_mul]
  cases n with
  | zero =>
    simp [gf102879, a102879, centralGF, invPow]
  | succ N =>
    have hterm : ∀ m ∈ Finset.range (N + 2),
        coeff m centralGF * coeff (N + 1) ((1 - X ^ 2) * X ^ m * invPow m) =
          if m ≤ N + 1 ∧ (N + 1 - m) % 2 = 0 then
            let k := (N + 1 - m) / 2
            (Nat.choose (2 * m) m : ℚ) *
              (((N + 1 : ℕ) : ℚ) * (-1 : ℚ) ^ k * (Nat.choose (N + 1 - k) k : ℚ) /
                ((N + 1 - k : ℕ) : ℚ))
          else 0 := by
      intro m _
      rw [coeff_chebyshev_basis m (N + 1) (Nat.succ_pos N)]
      simp only [centralGF, coeff_mk]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_filter]
    simp only [gf102879, coeff_mk, a102879, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => N + 1 - 2 * k) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [Finset.mem_filter, Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := Finset.mem_range.mp hk₁
      have h2 := Finset.mem_range.mp hk₂
      omega
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_range] at hm
      refine ⟨(N + 1 - m) / 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      have hd : (N + 1 - (N + 1 - 2 * k)) / 2 = k := by omega
      simp only [hd]
      ring

/-! ### Section 4: Parts (iii) and (ii) -/

private theorem part3_gf_bridge :
    ∃ S : ℚ⟦X⟧,
      S ^ 2 = 1 - 4 * X + 2 * X ^ 2 - 4 * X ^ 3 + X ^ 4 ∧
      coeff 0 S = 1 ∧
      S * gf102879 = 1 - X ^ 2 := by
  let v : ℚ⟦X⟧ := X * invPow 0
  have hv : HasSubst v := hasSubst_v
  let P : ℚ⟦X⟧ := 1 - 4 * X + 2 * X ^ 2 - 4 * X ^ 3 + X ^ 4
  let Fv : ℚ⟦X⟧ := PowerSeries.subst v centralGF
  have hFv_sq : (1 - 4 * v) * Fv ^ 2 = 1 := by
    have h := congrArg (PowerSeries.substAlgHom hv) centralGF_sq
    simp only [map_mul, map_sub, map_one, map_ofNat, map_pow, substAlgHom_eq,
      PowerSeries.subst_X hv] at h
    exact h
  have hP_rel : P * (invPow 0) ^ 2 = 1 - 4 * v := by
    have h1 : (1 + X ^ 2) ^ 2 * (P * (invPow 0) ^ 2) = (1 + X ^ 2) ^ 2 * (1 - 4 * v) := by
      have hmul : (1 + X ^ 2) * invPow 0 = 1 := invPow_zero_mul
      have hmul2 : (1 + X ^ 2) ^ 2 * (invPow 0) ^ 2 = 1 := by
        rw [← mul_pow, hmul, one_pow]
      calc (1 + X ^ 2) ^ 2 * (P * (invPow 0) ^ 2)
          = P * ((1 + X ^ 2) ^ 2 * (invPow 0) ^ 2) := by ring
        _ = P := by rw [hmul2, mul_one]
        _ = (1 + X ^ 2) ^ 2 - 4 * X * (1 + X ^ 2) := by simp only [P]; ring
        _ = (1 + X ^ 2) ^ 2 - 4 * X * ((1 + X ^ 2) * ((1 + X ^ 2) * invPow 0)) := by
            rw [hmul, mul_one]
        _ = (1 + X ^ 2) ^ 2 * (1 - 4 * v) := by simp only [v]; ring
    have h := congrArg (fun q : ℚ⟦X⟧ => (invPow 0) ^ 2 * q) h1
    have hinv2 : (invPow 0) ^ 2 * (1 + X ^ 2) ^ 2 = 1 := by
      rw [← mul_pow, mul_comm, invPow_zero_mul, one_pow]
    simpa [← mul_assoc, hinv2] using h
  let S : ℚ⟦X⟧ := P * invPow 0 * Fv
  refine ⟨S, ?_, ?_, ?_⟩
  · calc S ^ 2
        = P * ((P * (invPow 0) ^ 2) * Fv ^ 2) := by simp only [S]; ring
      _ = P * ((1 - 4 * v) * Fv ^ 2) := by rw [hP_rel]
      _ = P := by rw [hFv_sq, mul_one]
  · have hP0 : coeff 0 P = 1 := by simp [P, ← map_ofNat C]
    have hI0 : coeff 0 (invPow 0) = 1 := by simp [invPow]
    have hF0 : coeff 0 Fv = 1 := by
      have h0 := congrArg (coeff 0) gf102879_eq_subst
      have hgf0 : coeff 0 gf102879 = 1 := by simp [gf102879, a102879]
      have h1x : coeff 0 (1 - X ^ 2 : ℚ⟦X⟧) = 1 := by simp
      rw [coeff_zero_eq_constantCoeff, map_mul, map_mul, ← coeff_zero_eq_constantCoeff,
        hgf0, h1x, hI0, one_mul, one_mul] at h0
      exact h0.symm
    change coeff 0 (P * invPow 0 * Fv) = 1
    rw [coeff_zero_eq_constantCoeff, map_mul, map_mul, ← coeff_zero_eq_constantCoeff, hP0, hI0, hF0]
    ring
  · have hgf : gf102879 = (1 - X ^ 2) * invPow 0 * Fv := gf102879_eq_subst
    calc S * gf102879
        = (1 - X ^ 2) * ((P * (invPow 0) ^ 2) * Fv ^ 2) := by simp only [S, hgf]; ring
      _ = (1 - X ^ 2) * ((1 - 4 * v) * Fv ^ 2) := by rw [hP_rel]
      _ = 1 - X ^ 2 := by rw [hFv_sq, mul_one]

private theorem part2_chebyshev :
    ∀ n : ℕ, 4 ≤ n →
      (n : ℚ) * ((n : ℚ) - 3) * a102879 n -
        2 * (2 * (n : ℚ) - 1) * ((n : ℚ) - 3) * a102879 (n - 1) +
        2 * (2 - 4 * (n : ℚ) + (n : ℚ) ^ 2) * a102879 (n - 2) -
        2 * ((n : ℚ) - 1) * (2 * (n : ℚ) - 7) * a102879 (n - 3) +
        ((n : ℚ) - 1) * ((n : ℚ) - 4) * a102879 (n - 4) = 0 := by
  obtain ⟨S, hS1, hS0, hSG⟩ := part3_gf_bridge
  intro n hn
  have h := part1_parent S gf102879 hS1 hS0 hSG n hn
  simp only [gf102879, coeff_mk] at h
  linarith

end OMA.S_oeis_a102879_c2.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a102879_c2.main :=
  ⟨OMA.S_oeis_a102879_c2.Proof.part1_parent,
   OMA.S_oeis_a102879_c2.Proof.part2_chebyshev,
   OMA.S_oeis_a102879_c2.Proof.part3_gf_bridge⟩
