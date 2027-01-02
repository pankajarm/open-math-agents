import OMAStatements.S_oeis_a277930_c2
import Mathlib

/-!
Proof of the corrected edition of A277930.
Part (i) is the proof of the former edition on upstream main (proofs/oeis-a277930.lean),
copied with the namespace renamed.
Parts (ii) and (iii): with y = -k(k+1)x^2 and c the Catalan series (c = 1 + x c^2, Mathlib's
`catalanSeries_sq_mul_X_add_one`), the series S0 = 1 - 2 y c(y) has S0^2 = 1 - 4y, which gives
existence; uniqueness holds because S + R is a unit when both have constant coefficient 1.
Then A(k,x)(1-x^2) = (2k+1)x + S0 gives a(k,2n+2) = a(k,2n) - 2 A000108(n) (-k(k+1))^(n+1),
which is the former edition's `evenCoeff`, and the problem's Borel formula is the former
edition's `B` since binomial(n+s,n+1)(n+1) = binomial(n+s,n) s.
-/

open OMA.S_oeis_a277930_c2 Finset

namespace OMA.A277930C2

open Nat in
theorem part1 : ∀ k n : ℕ,
    evenCoeff k n = 1+2*(k : ℤ)+2*(-(k : ℤ))^(n+2)*
      (∑ i ∈ range (n+1), B n i*(k : ℤ)^i) := by
  intro k n
  simp only [B, sum_mul]
  rw [sum_comm, sum_congr rfl fun s h => show _ = C n s * (k + 1 : ℤ) ^ s by
    rw [add_pow, mul_sum]
    symm
    apply sum_subset_zero_on_sdiff <;> grind [choose_eq_zero_of_lt, one_pow]]
  let Q n m := ∑ s ∈ range (m + 1), C n s * (k + 1 : ℤ) ^ s
  have e n m : Q n (m + 1) = Q n m + C n (m + 1) * (k + 1) ^ (m + 1) := sum_range_succ ..
  have z n m : Q n m + k * Q (n + 1) m = C (n + 1) m * (k + 1) ^ (m + 1) := by
    induction m with
    | zero => simp [Q, C]; ring
    | succ m => grind [show C (n + 1) (m + 1) = C (n + 1) m + C n (m + 1) by grind [C, choose_succ_succ]]
  have c n : C n n = catalan n := by
    have := succ_mul_catalan_eq_centralBinom n
    have := choose_succ_right_eq (n + n) n
    simp [centralBinom, two_mul, C] at *
    zify at *
    nlinarith
  change _ = _ + _ * Q n n
  induction n with
  | zero => simp [evenCoeff, Q, C]; ring
  | succ n h =>
    have := z n (n + 1)
    have : C n (n + 1) = 0 := sub_eq_zero.2 (mod_cast choose_symm_add)
    simp only [evenCoeff, sum_range_succ _ (n + 1), mul_pow] at *
    grind

lemma borel_eq (n i : ℕ) : borel n i = (B n i : ℚ) := by
  have hC : ∀ s, (C n s : ℚ) = (((n : ℚ) - s + 1) / ((n : ℚ) + 1)) * (Nat.choose (n + s) n : ℚ) := by
    intro s
    have h := Nat.choose_succ_right_eq (n + s) n
    rw [show n + s - n = s by omega] at h
    have h' : ((Nat.choose (n + s) (n + 1) : ℕ) : ℚ) * ((n : ℚ) + 1) =
        (Nat.choose (n + s) n : ℚ) * s := by exact_mod_cast h
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    simp only [C, Int.cast_sub, Int.cast_natCast]
    field_simp
    linear_combination -h'
  rw [OMA.S_oeis_a277930_c2.borel, B]
  push_cast
  symm
  rw [← sum_subset (show Icc i n ⊆ range (n + 1) by
      intro s hs; simp at hs ⊢; omega)]
  · refine sum_congr rfl fun s _ => ?_
    rw [hC]; ring
  · intro s h1 hs
    simp only [mem_range, mem_Icc, not_and, not_le] at h1 hs
    have : s < i := by
      by_contra hc
      have := hs (by omega)
      omega
    simp [Nat.choose_eq_zero_of_lt this]

open PowerSeries

/-- The Catalan series over ℚ. -/
noncomputable def cat : PowerSeries ℚ := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries

lemma cat_eq : cat ^ 2 * X + 1 = cat := by
  have := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simpa [cat, map_pow, map_mul, map_add] using this

lemma coeff_cat (n : ℕ) : coeff n cat = (catalan n : ℚ) := by
  simp [cat, catalanSeries_coeff]

/-- e(x) = c(-u x^2). -/
noncomputable def ee (u : ℚ) : PowerSeries ℚ :=
  expand 2 two_ne_zero (rescale (-u) cat)

/-- y = -u x^2. -/
noncomputable def yy (u : ℚ) : PowerSeries ℚ := PowerSeries.C (-u) * X ^ 2

lemma ee_eq (u : ℚ) : ee u ^ 2 * yy u + 1 = ee u := by
  have h1 := congrArg (rescale (-u)) cat_eq
  simp only [map_add, map_mul, map_pow, map_one, rescale_X] at h1
  have h2 := congrArg (expand 2 two_ne_zero) h1
  simp only [map_add, map_mul, map_pow, map_one, expand_C, expand_X] at h2
  rw [ee, yy]
  linear_combination h2

lemma coeff_ee (u : ℚ) (n : ℕ) : coeff (2 * n) (ee u) = (-u) ^ n * catalan n := by
  rw [ee, coeff_expand_mul, coeff_rescale, coeff_cat]

/-- The square root S0 = 1 - 2 y e. -/
noncomputable def S0 (u : ℚ) : PowerSeries ℚ := 1 - 2 * (yy u * ee u)

lemma S0_sq (u : ℚ) : S0 u ^ 2 = 1 + (4 * u) • X ^ 2 := by
  have h := ee_eq u
  have : (4 * u) • (X : PowerSeries ℚ) ^ 2 = -4 * yy u := by
    rw [yy, smul_eq_C_mul, map_mul, map_neg, map_ofNat]; ring
  rw [this, S0]
  linear_combination (4 * yy u) * h

lemma S0_const (u : ℚ) : constantCoeff (S0 u) = 1 := by
  simp [S0, yy]

lemma sqrt_unique (S R : PowerSeries ℚ) (hS : constantCoeff S = 1) (hR : constantCoeff R = 1)
    (h : S ^ 2 = R ^ 2) : S = R := by
  have h0 : (S - R) * (S + R) = 0 := by linear_combination h
  have hne : S + R ≠ 0 := by
    intro h'
    have := congrArg constantCoeff h'
    rw [map_add, hS, hR, map_zero] at this
    norm_num at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hne)

lemma coeff_S0 (u : ℚ) (n : ℕ) :
    coeff (2 * n + 2) (S0 u) = -2 * (catalan n : ℚ) * (-u) ^ (n + 1) := by
  rw [S0, map_sub, coeff_one, if_neg (by omega), yy, mul_assoc,
    show (2 : PowerSeries ℚ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm, coeff_C_mul, coeff_C_mul,
    show 2 * n + 2 = 2 + 2 * n by ring, coeff_X_pow_mul', if_pos (by omega),
    show 2 + 2 * n - 2 = 2 * n by omega, coeff_ee]
  ring

lemma coeff_A (k : ℕ) (n : ℕ) :
    coeff (2 * n + 2) (Aseries k (S0 ((k : ℚ) * ((k : ℚ) + 1)))) = (evenCoeff k n : ℚ) := by
  set u : ℚ := (k : ℚ) * ((k : ℚ) + 1)
  set g : PowerSeries ℚ := (2 * (k : ℚ) + 1) • X + S0 u
  set A := Aseries k (S0 u)
  have hA : A * (1 - X ^ 2) = g := by
    simp only [A, Aseries, g]
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]
  have step : ∀ m, coeff (m + 2) A = coeff (m + 2) g + coeff m A := by
    intro m
    have := congrArg (coeff (m + 2)) hA
    rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow] at this
    linarith
  have g0 : coeff 0 A = 1 := by
    have := congrArg (coeff 0) hA
    rw [mul_sub, mul_one, map_sub, show (0 : ℕ) = 0 from rfl] at this
    have hz : coeff 0 (A * X ^ 2) = 0 := by
      rw [coeff_mul_X_pow', if_neg (by omega)]
    rw [hz, sub_zero] at this
    rw [this]
    simp [g, S0_const]
  have gc : ∀ n, coeff (2 * n + 2) g = -2 * (catalan n : ℚ) * (-u) ^ (n + 1) := by
    intro n
    simp only [g, map_add, map_smul, coeff_X, if_neg (show 2 * n + 2 ≠ 1 by omega), smul_zero,
      zero_add, coeff_S0]
  induction n with
  | zero =>
    rw [step, gc 0, show 2 * 0 = 0 from rfl, g0]
    simp [evenCoeff, u]
    ring
  | succ n ih =>
    rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by ring, step, ih,
      show 2 * n + 2 + 2 = 2 * (n + 1) + 2 by ring, gc (n + 1)]
    simp only [evenCoeff, sum_range_succ _ (n + 1)]
    push_cast
    simp only [u]
    ring

end OMA.A277930C2

open OMA.A277930C2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a277930_c2.main := by
  refine ⟨part1, fun k => ?_, fun k n S hS hsq => ?_⟩
  · refine ⟨S0 ((k : ℚ) * ((k : ℚ) + 1)), ⟨S0_const _, ?_⟩, fun R ⟨hR, hR2⟩ => ?_⟩
    · rw [S0_sq]; ring_nf
    · apply sqrt_unique R _ hR (S0_const _)
      rw [hR2, S0_sq]; ring_nf
  · have hS0 : S = S0 ((k : ℚ) * ((k : ℚ) + 1)) := by
      apply sqrt_unique S _ hS (S0_const _)
      rw [hsq, S0_sq]; ring_nf
    rw [hS0, coeff_A, part1]
    push_cast
    congr 1
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [borel_eq]
