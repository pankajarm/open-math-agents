import OMAStatements.S_oeis_a338632_c2
import Mathlib

open PowerSeries

/-!
Part (i). This block is the proof file on upstream main (proofs/oeis-a338632.lean; first proof by
@Volkopat in PR #34163, shortened by @romechenko in PR #58396), copied with namespaces renamed
and with the statement written out.
-/

namespace P338main

open OMA.S_oeis_a338632_c2

private lemma odd_mod4 (k : ℕ) :
    ((2 * k + 3 : ℕ) : ZMod 4) = if Even k then 3 else 1 := by
  by_cases h : Even k
  · rw [if_pos h]
    rcases h with ⟨m, rfl⟩
    have hmod : (2 * (m + m) + 3) % 4 = 3 := by omega
    rw [← ZMod.natCast_mod, hmod]; rfl
  · rw [if_neg h]
    have hodd : k % 2 = 1 := by
      by_contra hne; exact h ⟨k / 2, by omega⟩
    have hmod : (2 * k + 3) % 4 = 1 := by omega
    rw [← ZMod.natCast_mod, hmod]; rfl

theorem solution :
    ∀ (A : PowerSeries ℤ),
      PowerSeries.constantCoeff A = 1 →
      (∃ R : ℕ → PowerSeries ℤ,
        A - 1 = PowerSeries.X * R 0 ∧
        ∀ k : ℕ, R k * (A - ((2 * k + 3 : ℕ) : PowerSeries ℤ) * PowerSeries.X * R (k + 1)) = 1) →
      ∀ n : ℕ, 1 < n → PowerSeries.coeff n A % 4 = 2 := by
  intro A hA0 ⟨R, hR0, hRk⟩
  let φ : PowerSeries ℤ →+* PowerSeries (ZMod 4) := map (Int.castRingHom (ZMod 4))
  let a4 : PowerSeries (ZMod 4) := φ A
  let r : ℕ → PowerSeries (ZMod 4) := fun k => φ (R k)
  have ha4_0 : constantCoeff a4 = 1 := by
    dsimp only [a4, φ]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
        coeff_zero_eq_constantCoeff, hA0, map_one]
  have ha4_eq : a4 = 1 + PowerSeries.X * r 0 := by
    have h := congrArg φ hR0
    rw [map_sub, map_one, map_mul, map_X] at h
    exact eq_add_of_sub_eq' h
  have hrk_eq : ∀ k : ℕ,
      r k * (if Even k then a4 + PowerSeries.X * r (k + 1) else a4 - PowerSeries.X * r (k + 1)) = 1 := by
    intro k
    have h := congrArg φ (hRk k)
    rw [map_mul, map_sub, map_mul, map_mul, map_X, map_one] at h
    have hc : φ (((2 * k + 3 : ℕ) : PowerSeries ℤ)) =
        PowerSeries.C (if Even k then (3 : ZMod 4) else 1) := by
      rw [map_natCast, ← map_natCast (PowerSeries.C (R := ZMod 4)), odd_mod4]
    rw [hc] at h
    by_cases hk : Even k
    · rw [if_pos hk] at h ⊢
      have h3 : (PowerSeries.C (3 : ZMod 4)) = -1 := by
        rw [← map_one PowerSeries.C, ← map_neg]; congr 1
      rw [h3, neg_mul, one_mul, neg_mul, sub_neg_eq_add] at h
      exact h
    · rw [if_neg hk] at h ⊢
      rw [map_one, one_mul] at h
      exact h
  have hr_coeff : ∀ n : ℕ, ∀ k : ℕ,
      coeff n (r k) = if n = 0 then 1 else if Even k then 2 else 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k
      cases n with
      | zero =>
        rw [if_pos rfl]
        have h := congrArg constantCoeff (hrk_eq k)
        by_cases hk : Even k
        · rw [if_pos hk, map_mul, map_add, map_mul, constantCoeff_X, zero_mul,
              add_zero, ha4_0, mul_one, map_one] at h
          rw [coeff_zero_eq_constantCoeff, h]
        · rw [if_neg hk, map_mul, map_sub, map_mul, constantCoeff_X, zero_mul,
              sub_zero, ha4_0, mul_one, map_one] at h
          rw [coeff_zero_eq_constantCoeff, h]
      | succ m =>
        rw [if_neg (by omega)]
        have h := congrArg (coeff (m + 1)) (hrk_eq k)
        rw [coeff_one, if_neg (by omega : m + 1 ≠ 0)] at h
        by_cases hk : Even k
        · rw [if_pos hk] at h ⊢
          rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i j => coeff i (r k) * coeff j (a4 + PowerSeries.X * r (k + 1)))] at h
          rw [Finset.sum_range_succ, Finset.sum_range_succ'] at h
          have hhk1 : ¬ Even (k + 1) := by
            rcases hk with ⟨j, rfl⟩; rintro ⟨t, ht⟩; omega
          have hterm_j : ∀ j : ℕ, 1 ≤ j → j ≤ m + 1 →
              coeff j (a4 + PowerSeries.X * r (k + 1)) = 2 := by
            intro j hj1 hjm
            rw [map_add, ← pow_one (PowerSeries.X : PowerSeries (ZMod 4)),
                coeff_X_pow_mul', if_pos hj1]
            have ha_val : coeff j a4 = coeff (j - 1) (r 0) := by
              rw [ha4_eq, map_add, coeff_one, if_neg (by omega), zero_add,
                  ← pow_one (PowerSeries.X : PowerSeries (ZMod 4)), coeff_X_pow_mul',
                  if_pos hj1]
            rw [ha_val, ih (j - 1) (by omega) 0, ih (j - 1) (by omega) (k + 1)]
            by_cases hj : j - 1 = 0
            · rw [if_pos hj, if_pos hj]; decide
            · rw [if_neg hj, if_neg hj, if_pos (by decide : Even 0), if_neg hhk1]; decide
          have hmid : ∑ i ∈ Finset.range m,
              coeff (i + 1) (r k) *
                coeff (m + 1 - (i + 1)) (a4 + PowerSeries.X * r (k + 1)) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            rw [Finset.mem_range] at hi
            rw [ih (i + 1) (by omega) k, if_neg (by omega), if_pos hk,
                hterm_j (m + 1 - (i + 1)) (by omega) (by omega)]
            decide
          rw [hmid, zero_add, Nat.sub_zero, Nat.sub_self,
              ih 0 (by omega) k, if_pos rfl, hterm_j (m + 1) (by omega) le_rfl, one_mul,
              coeff_zero_eq_constantCoeff, map_add, map_mul,
              constantCoeff_X, zero_mul, add_zero, ha4_0, mul_one] at h
          have hsolve : ∀ x : ZMod 4, 2 + x = 0 → x = 2 := by decide
          exact hsolve _ h
        · rw [if_neg hk] at h ⊢
          rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i j => coeff i (r k) * coeff j (a4 - PowerSeries.X * r (k + 1)))] at h
          rw [Finset.sum_range_succ] at h
          have hhk1 : Even (k + 1) := by
            have hodd : k % 2 = 1 := by by_contra hne; exact hk ⟨k / 2, by omega⟩
            exact ⟨k / 2 + 1, by omega⟩
          have hlow : ∑ i ∈ Finset.range (m + 1),
              coeff i (r k) *
                coeff (m + 1 - i) (a4 - PowerSeries.X * r (k + 1)) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            rw [Finset.mem_range] at hi
            have hsub : coeff (m + 1 - i) (a4 - PowerSeries.X * r (k + 1)) = 0 := by
              rw [map_sub, ← pow_one (PowerSeries.X : PowerSeries (ZMod 4)),
                  coeff_X_pow_mul', if_pos (by omega)]
              have ha_val : coeff (m + 1 - i) a4 =
                  coeff (m + 1 - i - 1) (r 0) := by
                rw [ha4_eq, map_add, coeff_one, if_neg (by omega), zero_add,
                    ← pow_one (PowerSeries.X : PowerSeries (ZMod 4)), coeff_X_pow_mul',
                    if_pos (by omega)]
              rw [ha_val, ih (m + 1 - i - 1) (by omega) 0, ih (m + 1 - i - 1) (by omega) (k + 1)]
              by_cases hj : m + 1 - i - 1 = 0
              · rw [if_pos hj, if_pos hj, sub_self]
              · rw [if_neg hj, if_neg hj, if_pos (by decide : Even 0), if_pos hhk1, sub_self]
            rw [hsub, mul_zero]
          rw [hlow, zero_add, Nat.sub_self, coeff_zero_eq_constantCoeff,
              map_sub, map_mul, constantCoeff_X, zero_mul, sub_zero, ha4_0, mul_one] at h
          exact h
  intro n hn
  have h2 : ((coeff n A : ℤ) : ZMod 4) = 2 := by
    have h1 : ((coeff n A : ℤ) : ZMod 4) = coeff n a4 := by
      dsimp only [a4, φ]; rw [coeff_map]; rfl
    rw [h1, ha4_eq, map_add, coeff_one, if_neg (by omega), zero_add,
        ← pow_one (PowerSeries.X : PowerSeries (ZMod 4)), coeff_X_pow_mul',
        if_pos (by omega), hr_coeff (n - 1) 0, if_neg (by omega), if_pos (by decide : Even 0)]
  have hdvd : ((4 : ℕ) : ℤ) ∣ coeff n A - 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h2]; decide
  rcases hdvd with ⟨q, hq⟩
  norm_num at hq
  omega

end P338main

namespace P338c2
open PowerSeries Finset OMA.S_oeis_a338632_c2

def r : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n + 1, k => -∑ j : Fin (n + 1), (r j 0 - (2 * k + 3) * r j (k + 1)) * r (n - j) k
termination_by n _ => n
decreasing_by all_goals omega

lemma r_succ (n k : ℕ) : r (n + 1) k =
    -∑ j ∈ range (n + 1), (r j 0 - (2 * k + 3) * r j (k + 1)) * r (n - j) k := by
  rw [r, Fin.sum_univ_eq_sum_range (fun j => (r j 0 - (2 * k + 3) * r j (k + 1)) * r (n - j) k)]

/-- The coefficient identity behind both existence and uniqueness. -/
lemma key (A : PowerSeries ℤ) (R : ℕ → PowerSeries ℤ) (h0 : constantCoeff A = 1)
    (h1 : A - 1 = X * R 0) (k n : ℕ) :
    coeff (n + 1) (R k * (A - ((2 * k + 3 : ℕ) : PowerSeries ℤ) * X * R (k + 1))) =
      coeff (n + 1) (R k) + ∑ j ∈ range (n + 1),
        (coeff j (R 0) - (2 * k + 3) * coeff j (R (k + 1))) * coeff (n - j) (R k) := by
  have hA : ∀ j, coeff (j + 1) A = coeff j (R 0) := by
    intro j
    have := congrArg (coeff (j + 1)) h1
    simpa [coeff_succ_X_mul] using this
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => coeff a (A - ((2 * k + 3 : ℕ) : PowerSeries ℤ) * X * R (k + 1)) * coeff b (R k)),
    sum_range_succ']
  have hc : ((2 * k + 3 : ℕ) : PowerSeries ℤ) = C ((2 * k + 3 : ℕ) : ℤ) := by simp
  rw [add_comm]
  congr 1
  · have hD0 : coeff 0 (A - ((2 * k + 3 : ℕ) : PowerSeries ℤ) * X * R (k + 1)) = 1 := by
      rw [hc, map_sub, coeff_zero_eq_constantCoeff_apply, h0, mul_assoc, coeff_C_mul,
        coeff_zero_X_mul, mul_zero, sub_zero]
    rw [hD0, one_mul, Nat.sub_zero]
  · apply sum_congr rfl
    intro j _
    rw [hc, map_sub, hA, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
    push_cast
    congr 2

lemma sol_coeff (A : PowerSeries ℤ) (h : CF A) : ∀ R : ℕ → PowerSeries ℤ,
    A - 1 = X * R 0 → (∀ k : ℕ, R k * (A - ((2 * k + 3 : ℕ) : PowerSeries ℤ) * X * R (k + 1)) = 1) →
    ∀ n k, coeff n (R k) = r n k := by
  intro R h1 h2 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    rcases n with _ | n
    · have := congrArg constantCoeff (h2 k)
      rw [map_mul, map_sub, h.1] at this
      simp at this
      rw [coeff_zero_eq_constantCoeff_apply, this, r]
    · have := congrArg (coeff (n + 1)) (h2 k)
      rw [key A R h.1 h1, coeff_one, if_neg (by omega)] at this
      rw [r_succ, eq_neg_iff_add_eq_zero, ← this]
      congr 1
      apply sum_congr rfl
      intro j hj
      simp only [mem_range] at hj
      rw [ih j (by omega), ih j (by omega), ih (n - j) (by omega)]

noncomputable def Aser : PowerSeries ℤ := mk fun n => if n = 0 then 1 else r (n - 1) 0
noncomputable def Rser (k : ℕ) : PowerSeries ℤ := mk fun n => r n k

lemma Aser_cf : CF Aser := by
  have h0 : constantCoeff Aser = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, Aser, coeff_mk, if_pos rfl]
  have h1 : Aser - 1 = X * Rser 0 := by
    ext n
    rcases n with _ | n
    · simp [Aser]
    · simp [Aser, Rser, coeff_succ_X_mul, coeff_one]
  refine ⟨h0, Rser, h1, fun k => ?_⟩
  ext n
  rcases n with _ | n
  · simp [Aser, Rser, r]
  · rw [key Aser Rser h0 h1, coeff_one, if_neg (by omega)]
    simp only [Rser, coeff_mk]
    rw [r_succ]
    ring

theorem exists_unique : ∃! A : PowerSeries ℤ, CF A := by
  refine ⟨Aser, Aser_cf, fun A hA => ?_⟩
  obtain ⟨R, h1, h2⟩ := hA.2
  obtain ⟨R', h1', h2'⟩ := Aser_cf.2
  have e := sol_coeff A hA R h1 h2
  have e' := sol_coeff Aser Aser_cf R' h1' h2'
  have : R 0 = R' 0 := by ext n; rw [e, e']
  rw [← sub_add_cancel A 1, h1, this, ← h1', sub_add_cancel]

end P338c2

namespace Q338c2
open PowerSeries OMA.S_oeis_a338632_c2

/-- n has base-3 digits 0 and 1 only. -/
def B01 (n : ℕ) : Prop := ∀ d ∈ Nat.digits 3 n, d ≤ 1

lemma B01_iff (n : ℕ) : B01 n ↔ n % 3 ≤ 1 ∧ B01 (n / 3) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [B01]
  · unfold B01
    rw [Nat.digits_def' (by norm_num) hn]
    simp

noncomputable def q (n : ℕ) : ZMod 3 := by
  classical exact if B01 n then 1 else 0

noncomputable def Q : PowerSeries (ZMod 3) := mk q

lemma pow_three (F : PowerSeries (ZMod 3)) : F ^ 3 = expand 3 (by norm_num) F := by
  ext n
  have h1 : coeff n (F ^ 3) = (trunc (n + 1) (F ^ 3)).coeff n := by
    rw [coeff_trunc, if_pos (by omega)]
  rw [h1, ← trunc_trunc_pow, coeff_trunc, if_pos (by omega), ← Polynomial.coe_pow,
    Polynomial.coeff_coe]
  have hfr : (trunc (n + 1) F) ^ 3 = Polynomial.expand (ZMod 3) 3 (trunc (n + 1) F) := by
    rw [← Polynomial.map_frobenius_expand 3, ZMod.frobenius_zmod, Polynomial.map_id]
  rw [hfr, Polynomial.coeff_expand (by norm_num), coeff_expand]
  split_ifs with h
  · rw [coeff_trunc, if_pos (by omega)]
  · rfl


lemma q_three (m r : ℕ) (hr : r < 3) : q (3 * m + r) = if r ≤ 1 then q m else 0 := by
  unfold q
  rw [B01_iff, show (3 * m + r) % 3 = r by omega, show (3 * m + r) / 3 = m by omega]
  split_ifs <;> simp_all

lemma coeff_one_add_X_mul (G : PowerSeries (ZMod 3)) (n : ℕ) :
    coeff (n + 1) ((1 + X) * G) = coeff (n + 1) G + coeff n G := by
  rw [add_mul, one_mul, map_add, coeff_succ_X_mul]

lemma Q_rec : Q = (1 + X) * expand 3 (by norm_num) Q := by
  ext n
  rcases n with _ | n
  · simp [Q, q, B01]
  · rw [coeff_one_add_X_mul, coeff_expand, coeff_expand]
    simp only [Q, coeff_mk]
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
    · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
      rw [if_neg (by omega), if_pos (by omega), q_three m 1 (by norm_num), if_pos (by norm_num),
        show 3 * m / 3 = m by omega, zero_add]
    · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 1 := ⟨n / 3, by omega⟩
      rw [if_neg (by omega), if_neg (by omega), show 3 * m + 1 + 1 = 3 * m + 2 by ring,
        q_three m 2 (by norm_num), if_neg (by norm_num), add_zero]
    · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 2 := ⟨n / 3, by omega⟩
      rw [if_pos (by omega), if_neg (by omega), show 3 * m + 2 + 1 = 3 * (m + 1) + 0 by ring,
        q_three (m + 1) 0 (by norm_num), if_pos (by norm_num), add_zero,
        show (3 * (m + 1) + 0) / 3 = m + 1 by omega]

lemma Q0 : constantCoeff Q = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [Q, q, B01]

lemma Q_sq : (1 + X) * Q ^ 2 = 1 := by
  have h := Q_rec
  rw [← pow_three] at h
  have hQ : Q ≠ 0 := fun h0 => by have := Q0; rw [h0, map_zero] at this; exact zero_ne_one this
  have : Q * (1 - (1 + X) * Q ^ 2) = 0 := by
    calc Q * (1 - (1 + X) * Q ^ 2) = Q - (1 + X) * Q ^ 3 := by ring
      _ = 0 := by rw [← h, sub_self]
  have := (mul_eq_zero.1 this).resolve_left hQ
  exact (sub_eq_zero.1 this).symm

/-- E = 2 + 2 (1 + X) Q, the reduction mod 3 of A. -/
noncomputable def E : PowerSeries (ZMod 3) := 2 + 2 * ((1 + X) * Q)

lemma E_eq : E ^ 2 - E = X := by
  have h3 : (3 : PowerSeries (ZMod 3)) = 0 := by
    rw [show (3 : PowerSeries (ZMod 3)) = C (3 : ZMod 3) by rw [map_ofNat]]
    rw [show (3 : ZMod 3) = 0 by decide, map_zero]
  unfold E
  linear_combination 4 * (1 + X) * Q_sq + (2 + 2 * ((1 + X) * Q) + X) * h3

lemma unique_root (F : PowerSeries (ZMod 3)) (h0 : constantCoeff F = 1) (h : F ^ 2 - F = X) :
    F = E := by
  have h' : (F - E) * (F + E - 1) = 0 := by linear_combination h - E_eq
  have hne : F + E - 1 ≠ 0 := by
    intro h1
    have := congrArg constantCoeff h1
    rw [map_sub, map_add, h0, map_one, map_zero] at this
    have hE : constantCoeff E = 1 := by
      unfold E
      simp [Q0]
      decide
    rw [hE] at this
    exact absurd this (by decide)
  exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right hne)

lemma coeff_E (n : ℕ) : coeff (n + 1) E = 2 * (q (n + 1) + q n) := by
  unfold E
  rw [map_add, mul_comm (2 : PowerSeries (ZMod 3)), show (2 : PowerSeries (ZMod 3)) = C 2 by rw [map_ofNat],
    coeff_mul_C, coeff_C, if_neg (by omega), zero_add, coeff_one_add_X_mul]
  simp [Q]
  ring


lemma reduce (A : PowerSeries ℤ) (R : ℕ → PowerSeries ℤ) (h0 : constantCoeff A = 1)
    (h1 : A - 1 = X * R 0)
    (h2 : R 0 * (A - ((2 * 0 + 3 : ℕ) : PowerSeries ℤ) * X * R (0 + 1)) = 1) :
    PowerSeries.map (Int.castRingHom (ZMod 3)) A = E := by
  set φ := PowerSeries.map (Int.castRingHom (ZMod 3))
  have h3 : ((2 * 0 + 3 : ℕ) : PowerSeries (ZMod 3)) = 0 := by
    rw [← map_natCast (C (R := ZMod 3)), show ((2 * 0 + 3 : ℕ) : ZMod 3) = 0 by decide, map_zero]
  have e1 := congrArg φ h1
  have e2 := congrArg φ h2
  simp only [map_sub, map_mul, map_one, map_natCast, map_X, φ] at e1 e2
  rw [h3, zero_mul, zero_mul, sub_zero] at e2
  apply unique_root
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h0]
    simp
  · linear_combination (φ A) * e1 + X * e2

lemma mod_iff (z : ℤ) (c : ℕ) (hc : c < 3) : z % 3 = c ↔ (z : ZMod 3) = c := by
  rw [← ZMod.intCast_mod z 3]
  have h1 : 0 ≤ z % 3 := Int.emod_nonneg _ (by norm_num)
  have h2 : z % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  generalize z % 3 = w at h1 h2 ⊢
  interval_cases w <;> interval_cases c <;> decide

lemma B01_three (m r : ℕ) (hr : r < 3) : B01 (3 * m + r) ↔ r ≤ 1 ∧ B01 m := by
  rw [B01_iff, show (3 * m + r) % 3 = r by omega, show (3 * m + r) / 3 = m by omega]

lemma B01_zero : B01 0 := by simp [B01]

/-- No three-term progression in B01 except the constant one. -/
lemma B01_ap : ∀ y x z : ℕ, B01 x → B01 y → B01 z → x + z = 2 * y → x = z := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro x z hx hy hz he
    rw [B01_iff] at hx hy hz
    have hx1 := hx.1; have hy1 := hy.1; have hz1 := hz.1
    rcases Nat.eq_zero_or_pos y with rfl | hy0
    · omega
    have e : x % 3 = y % 3 ∧ z % 3 = y % 3 := by
      rcases (by omega : x % 3 = 0 ∨ x % 3 = 1) with h1 | h1 <;>
      rcases (by omega : y % 3 = 0 ∨ y % 3 = 1) with h2 | h2 <;>
      rcases (by omega : z % 3 = 0 ∨ z % 3 = 1) with h3 | h3 <;> omega
    have := ih (y / 3) (by omega) (x / 3) (z / 3) hx.2 hy.2 hz.2 (by omega)
    omega

/-- Every number outside B01 ends a progression u < v < m in B01. -/
lemma B01_gap : ∀ m : ℕ, ¬ B01 m → ∃ u v, u < v ∧ v < m ∧ B01 u ∧ B01 v ∧ u + m = 2 * v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 3 ∧ m = 3 * t + r := ⟨m / 3, m % 3, by omega, by omega⟩
    rw [B01_three t r hr] at hm
    by_cases h2 : r = 2
    · subst h2
      by_cases ht : B01 t
      · exact ⟨3 * t, 3 * t + 1, by omega, by omega, (B01_three t 0 (by norm_num)).2 ⟨by norm_num, ht⟩,
          (B01_three t 1 (by norm_num)).2 ⟨by norm_num, ht⟩, by omega⟩
      · obtain ⟨u, v, huv, hvt, hu, hv, he⟩ := ih t (by omega) ht
        exact ⟨3 * u, 3 * v + 1, by omega, by omega, (B01_three u 0 (by norm_num)).2 ⟨by norm_num, hu⟩,
          (B01_three v 1 (by norm_num)).2 ⟨by norm_num, hv⟩, by omega⟩
    · have ht : ¬ B01 t := fun ht => hm ⟨by omega, ht⟩
      have t0 : t ≠ 0 := by rintro rfl; exact ht B01_zero
      obtain ⟨u, v, huv, hvt, hu, hv, he⟩ := ih t (by omega) ht
      exact ⟨3 * u + r, 3 * v + r, by omega, by omega, (B01_three u r hr).2 ⟨by omega, hu⟩,
        (B01_three v r hr).2 ⟨by omega, hv⟩, by omega⟩

/-- The digit description of S(0,2). -/
def D (n : ℕ) : Prop := n % 3 ≠ 1 ∧ B01 (n / 3)

lemma D_ap (x y z : ℕ) (hx : D x) (hy : D y) (hz : D z) (he : x + z = 2 * y) : x = z := by
  have e : x % 3 = y % 3 ∧ z % 3 = y % 3 := by
    have := hx.1; have := hy.1; have := hz.1
    rcases (by omega : x % 3 = 0 ∨ x % 3 = 2) with h1 | h1 <;>
    rcases (by omega : y % 3 = 0 ∨ y % 3 = 2) with h2 | h2 <;>
    rcases (by omega : z % 3 = 0 ∨ z % 3 = 2) with h3 | h3 <;> omega
  have := B01_ap (y / 3) (x / 3) (z / 3) hx.2 hy.2 hz.2 (by omega)
  omega

lemma D_gap (n : ℕ) (hn : 2 < n) (h : ¬ D n) :
    ∃ y < n, ∃ x < y, D x ∧ D y ∧ x + n = 2 * y := by
  by_cases h1 : n % 3 = 1
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 1 := ⟨n / 3, by omega⟩
    by_cases hb : B01 (m - 1)
    · refine ⟨3 * (m - 1) + 2, by omega, 3 * (m - 1), by omega, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, by omega⟩
      · rwa [show 3 * (m - 1) / 3 = m - 1 by omega]
      · rwa [show (3 * (m - 1) + 2) / 3 = m - 1 by omega]
    · obtain ⟨u, v, huv, hvm, hu, hv, he⟩ := B01_gap (m - 1) hb
      refine ⟨3 * v + 2, by omega, 3 * u, by omega, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, by omega⟩
      · rwa [show 3 * u / 3 = u by omega]
      · rwa [show (3 * v + 2) / 3 = v by omega]
  · have hb : ¬ B01 (n / 3) := fun hb => h ⟨h1, hb⟩
    obtain ⟨u, v, huv, hvm, hu, hv, he⟩ := B01_gap (n / 3) hb
    refine ⟨3 * v + n % 3, by omega, 3 * u + n % 3, by omega, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, by omega⟩
    · rwa [show (3 * u + n % 3) / 3 = u by omega]
    · rwa [show (3 * v + n % 3) / 3 = v by omega]

lemma inS_iff (m : ℕ) : inS m = true ↔ m = 0 ∨ m = 2 ∨
    (2 < m ∧ ¬ ∃ y < m, ∃ x < y, inS x = true ∧ inS y = true ∧ x + m = 2 * y) := by
  rw [inS]
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.any_eq_false, List.any_eq_true, List.mem_attach, true_and, Subtype.exists, List.mem_range]
  constructor
  · rintro ((h | h) | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨h1, ?_⟩)
      rintro ⟨y, hy, x, hx, h⟩
      exact h2 ⟨y, List.mem_range.2 hy⟩ trivial ⟨x, hx, ⟨h.1, h.2.1⟩, h.2.2⟩
  · rintro (h | h | ⟨h1, h2⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · refine Or.inr ⟨h1, ?_⟩
      rintro ⟨y, hy⟩ - ⟨x, hx, ⟨a, b⟩, c⟩
      exact h2 ⟨y, List.mem_range.1 hy, x, hx, a, b, c⟩

lemma inS_D : ∀ n, inS n = true ↔ D n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [inS_iff]
    have hE : (∃ y < n, ∃ x < y, inS x = true ∧ inS y = true ∧ x + n = 2 * y) ↔
        (∃ y < n, ∃ x < y, D x ∧ D y ∧ x + n = 2 * y) := by
      constructor
      · rintro ⟨y, hy, x, hx, a, b, c⟩
        exact ⟨y, hy, x, hx, (ih x (by omega)).1 a, (ih y hy).1 b, c⟩
      · rintro ⟨y, hy, x, hx, a, b, c⟩
        exact ⟨y, hy, x, hx, (ih x (by omega)).2 a, (ih y hy).2 b, c⟩
    rw [hE]
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 2 < n) with rfl | rfl | rfl | hn
    · simp [D, B01_zero]
    · simp [D]
    · simp [D, B01_zero]
    · constructor
      · rintro (h | h | ⟨_, h⟩)
        · omega
        · omega
        · by_contra hd
          exact h (D_gap n hn hd)
      · intro hd
        refine Or.inr (Or.inr ⟨hn, ?_⟩)
        rintro ⟨y, hy, x, hx, dx, dy, he⟩
        have := D_ap x y n dx dy hd he
        omega

lemma Gen_iff (n : ℕ) : Gen n ↔ n % 3 = 1 ∧ B01 (n / 3) := by
  constructor
  · intro h
    induction h with
    | one => exact ⟨rfl, B01_zero⟩
    | @left x hx ih =>
      refine ⟨by omega, ?_⟩
      rw [show (3 * x - 2) / 3 = 3 * (x / 3) + 0 by omega, B01_three _ 0 (by norm_num)]
      exact ⟨by norm_num, ih.2⟩
    | @right x hx ih =>
      refine ⟨by omega, ?_⟩
      rw [show (3 * x + 1) / 3 = 3 * (x / 3) + 1 by omega, B01_three _ 1 (by norm_num)]
      exact ⟨by norm_num, ih.2⟩
  · intro h
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      obtain ⟨h1, hb⟩ := h
      obtain ⟨s, rfl⟩ : ∃ s, n = 3 * s + 1 := ⟨n / 3, by omega⟩
      rw [show (3 * s + 1) / 3 = s by omega] at hb
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · exact Gen.one
      obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 3 ∧ s = 3 * t + r := ⟨s / 3, s % 3, by omega, by omega⟩
      rw [B01_three t r hr] at hb
      have hx : Gen (3 * t + 1) := ih _ (by omega) ⟨by omega, by rw [show (3 * t + 1) / 3 = t by omega]; exact hb.2⟩
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · have := Gen.left hx
        rwa [show 3 * (3 * t + 1) - 2 = 3 * (3 * t + 0) + 1 by omega] at this
      · have := Gen.right hx
        rwa [show 3 * (3 * t + 1) + 1 = 3 * (3 * t + 1) + 1 by omega] at this

end Q338c2


namespace Q338c2
open PowerSeries OMA.S_oeis_a338632_c2

lemma Gen_inf : (Set.ofPred Gen).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  induction a with
  | zero => exact ⟨1, Gen.one, by norm_num⟩
  | succ a ih =>
    obtain ⟨b, hb, hab⟩ := ih
    exact ⟨3 * b + 1, Gen.right hb, by omega⟩

lemma S_inf : (Set.ofPred (fun m => inS m = true)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  have : ∃ b, a < b ∧ B01 b := by
    induction a with
    | zero => exact ⟨1, by norm_num, (B01_three 0 1 (by norm_num)).2 ⟨le_rfl, B01_zero⟩⟩
    | succ a ih =>
      obtain ⟨b, hab, hb⟩ := ih
      exact ⟨3 * b + 0, by omega, (B01_three b 0 (by norm_num)).2 ⟨by norm_num, hb⟩⟩
  obtain ⟨b, hab, hb⟩ := this
  refine ⟨3 * b, ?_, by omega⟩
  show inS (3 * b) = true
  rw [inS_D]
  exact ⟨by omega, by rwa [show 3 * b / 3 = b by omega]⟩

lemma A191107_iff (n : ℕ) : (∃ k : ℕ, 1 ≤ k ∧ n = A191107 k) ↔ Gen n := by
  constructor
  · rintro ⟨k, -, rfl⟩
    exact Nat.nth_mem_of_infinite Gen_inf _
  · intro h
    have : n ∈ Set.range (Nat.nth Gen) := by
      rw [Nat.range_nth_of_infinite Gen_inf]; exact h
    obtain ⟨j, hj⟩ := this
    exact ⟨j + 1, by omega, by simp [A191107, hj]⟩

lemma A186776_iff (n : ℕ) (hn : 0 < n) : (∃ k : ℕ, 2 ≤ k ∧ n = A186776 k) ↔ inS n = true := by
  have h0 : Nat.nth (fun m => inS m = true) 0 = 0 := Nat.nth_zero_of_zero ((inS_D 0).2 ⟨by decide, by simpa using B01_zero⟩)
  constructor
  · rintro ⟨k, -, rfl⟩
    exact Nat.nth_mem_of_infinite S_inf _
  · intro h
    have : n ∈ Set.range (Nat.nth (fun m => inS m = true)) := by
      rw [Nat.range_nth_of_infinite S_inf]; exact h
    obtain ⟨j, hj⟩ := this
    have hj0 : j ≠ 0 := by rintro rfl; omega
    exact ⟨j + 1, by omega, by simp [A186776, hj]⟩

lemma final (n : ℕ) (hn : 0 < n) (z : ℤ) (hz : (z : ZMod 3) = 2 * (q n + q (n - 1))) :
    (z % 3 = 1 ↔ Gen n) ∧ (z % 3 = 2 ↔ inS n = true) := by
  have m1 := mod_iff z 1 (by norm_num)
  have m2 := mod_iff z 2 (by norm_num)
  simp only [Nat.cast_one, Nat.cast_ofNat] at m1 m2
  rw [m1, m2, hz, Gen_iff, inS_D]
  unfold D q
  obtain ⟨t, s, hs, rfl⟩ : ∃ t s, s < 3 ∧ n = 3 * t + s := ⟨n / 3, n % 3, by omega, by omega⟩
  rw [show (3 * t + s) % 3 = s by omega, show (3 * t + s) / 3 = t by omega, B01_three t s hs]
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
  · rw [show 3 * t + 0 - 1 = 3 * (t - 1) + 2 by omega, B01_three _ 2 (by norm_num)]
    by_cases hb : B01 t <;> simp [hb] <;> decide
  · rw [show 3 * t + 1 - 1 = 3 * t + 0 by omega, B01_three _ 0 (by norm_num)]
    by_cases hb : B01 t <;> simp [hb] <;> decide
  · rw [show 3 * t + 2 - 1 = 3 * t + 1 by omega, B01_three _ 1 (by norm_num)]
    by_cases hb : B01 t <;> simp [hb] <;> decide

theorem part3 : ∀ A : PowerSeries ℤ, CF A → ∀ n : ℕ, 0 < n →
    (PowerSeries.coeff n A % 3 = 1 ↔ ∃ k : ℕ, 1 ≤ k ∧ n = A191107 k) ∧
    (PowerSeries.coeff n A % 3 = 2 ↔ ∃ k : ℕ, 2 ≤ k ∧ n = A186776 k) := by
  intro A hA n hn
  obtain ⟨R, h1, h2⟩ := hA.2
  have hE := reduce A R hA.1 h1 (h2 0)
  have hc : ((PowerSeries.coeff n A : ℤ) : ZMod 3) = 2 * (q n + q (n - 1)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, ← coeff_E, ← hE, coeff_map]
    simp
  obtain ⟨f1, f2⟩ := final n hn _ hc
  rw [A191107_iff, A186776_iff n hn]
  exact ⟨f1, f2⟩

end Q338c2

theorem OMA.solution : type_of% @OMA.S_oeis_a338632_c2.main :=
  ⟨P338main.solution, P338c2.exists_unique, Q338c2.part3⟩
