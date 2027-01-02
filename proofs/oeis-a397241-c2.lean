import OMAStatements.S_oeis_a397241_c2
import Mathlib

/-!
# A397241: the congruences mod 2, 3 and 4, and existence of A

Part (i), all terms odd, is the proof file now on upstream main for oeis-a397241 (PR #58221 by
@romechenko, shortening the proof of PR #30363 by @Volkopat), copied with namespaces renamed
(namespace `Hanna241P`) and one name written in full (`Finset.HasAntidiagonal.antidiagonal`, since
this file imports all of Mathlib, where `Finset.antidiagonal` names another definition). Sequence and conjectures: Paul D. Hanna, https://oeis.org/A397241.

Parts (ii) to (iv) are in namespace `Hanna241c2`. `BZ` is (1-2x^3)/(1-x), with coefficients
1, 1, 1, -1, -1, ... (`BZ_coeff`). `agree` is the induction of part (i) over any commutative ring:
two series with constant term 1 and equal [x^1] that both satisfy the relation are equal.
Mod 3 (`EB3`): B = (1+x^3)/(1-x), `E3` is x -> x^3, B^3 = E3 B (`B3cube`),
B = (1+x+x^2) * E3 V with V = (1+x)/(1-x) (`B3decomp`), and [x^(r+1)] V * B^(r+1) = 0 (`lagV`, from
`lag`: [x^(n+1)] f^(n+1) = [x^n] f^n * f'). Mod 4 (`EB4`): (1+2x^3)^m = 1 + 2m x^3 (`pow4`) and the
coefficients are binomials (`cB4`, `I2`). Existence: `Q k` is the truncation fixed up to degree
k+1, `Asol` its limit.
-/

namespace Hanna241P

open PowerSeries

private lemma coeff_pow_diff {R : Type*} [CommRing R] (f g : PowerSeries R) (n m : ℕ)
    (h0 : constantCoeff f = 1) (hagree : ∀ k < n, coeff k f = coeff k g) (hn : 0 < n) :
    coeff n (f ^ m) - coeff n (g ^ m) = (m : R) * (coeff n f - coeff n g) := by
  have hg0 : constantCoeff g = 1 := by
    rw [← coeff_zero_eq_constantCoeff, ← hagree 0 hn, coeff_zero_eq_constantCoeff, h0]
  obtain ⟨T, hT⟩ : (X : PowerSeries R) ^ n ∣ f - g := X_pow_dvd_iff.mpr fun k hk => by simp [hagree k hk]
  have shift : ∀ U : PowerSeries R, coeff n (X ^ n * U) = constantCoeff U := fun U => by
    simpa [coeff_zero_eq_constantCoeff] using coeff_X_pow_mul U n 0
  have hfac : f ^ m - g ^ m = X ^ n * (T * ∑ i ∈ Finset.range m, f ^ i * g ^ (m - 1 - i)) := by
    rw [← (Commute.all f g).mul_geom_sum₂ m, hT, mul_assoc]
  rw [← map_sub, hfac, shift, map_mul,
    show constantCoeff T = coeff n f - coeff n g by rw [← map_sub, hT, shift], mul_comm]
  simp [h0, hg0]

private lemma coeff_U_pow (m : ℕ) (hm : 1 ≤ m) :
    ∀ k : ℕ, coeff k ((mk fun _ => (1 : ZMod 2)) ^ m) = (Nat.choose (k + m - 1) k : ZMod 2) := by
  induction m with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => intro k; simp
    | succ i =>
      intro k
      rw [pow_succ, coeff_mul]
      have h1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          coeff p.1 ((mk fun _ => (1 : ZMod 2)) ^ (i + 1)) * coeff p.2 (mk fun _ => (1 : ZMod 2)) =
            (Nat.choose (p.1 + i) p.1 : ZMod 2) := fun p _ => by
        rw [ih (by omega) p.1, coeff_mk, mul_one, show p.1 + (i + 1) - 1 = p.1 + i by omega]
      rw [Finset.sum_congr rfl h1, ← Nat.cast_sum,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x _ => Nat.choose (x + i) x),
        show k + (i + 1 + 1) - 1 = k + i + 1 by omega]
      congr 1; clear h1 ih
      induction k with
      | zero => simp
      | succ t iht =>
        rw [Finset.sum_range_succ, iht, show t + 1 + i = t + i + 1 by omega]
        exact (Nat.choose_succ_succ (t + i + 1) t).symm

private lemma even_central (m : ℕ) (hm : 1 ≤ m) : 2 ∣ Nat.choose (2 * m) m := by
  have h := Nat.add_one_mul_choose_eq (2 * m - 1) (m - 1)
  rw [show 2 * m - 1 + 1 = 2 * m by omega, show m - 1 + 1 = m by omega] at h
  exact ⟨Nat.choose (2 * m - 1) (m - 1), Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by linarith)⟩

theorem parent_main : ∀ (A : PowerSeries ℤ),
    PowerSeries.constantCoeff A = 1 →
    PowerSeries.coeff 1 A = 1 →
    (∀ n : ℕ, 1 < n →
      (n : ℤ) * PowerSeries.coeff n (A ^ n) =
      ((n : ℤ) - 1) * PowerSeries.coeff n (A ^ (n + 1))) →
    ∀ n : ℕ, Odd (PowerSeries.coeff n A) := by
  intro A hA0 hA1 hEq n
  rw [← ZMod.intCast_eq_one_iff_odd]
  let a : PowerSeries (ZMod 2) := map (Int.castRingHom (ZMod 2)) A
  let U : PowerSeries (ZMod 2) := mk fun _ => 1
  suffices h : ∀ k : ℕ, coeff k a = 1 by
    simpa [a, coeff_map] using h n
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | j
    · change (Int.castRingHom (ZMod 2)) (coeff 0 A) = 1
      rw [coeff_zero_eq_constantCoeff, hA0, map_one]
    · change (Int.castRingHom (ZMod 2)) (coeff 1 A) = 1
      rw [hA1, map_one]
    · set r := j + 2
      have hagree : ∀ t < r, coeff t a = coeff t U := fun t ht => by rw [ih t ht, coeff_mk]
      have ha0 : constantCoeff a = 1 := by rw [← coeff_zero_eq_constantCoeff]; exact ih 0 (by omega)
      have hd1 := coeff_pow_diff a U r r ha0 hagree (by omega)
      have hd2 := coeff_pow_diff a U r (r + 1) ha0 hagree (by omega)
      have hrel := congrArg (Int.castRingHom (ZMod 2)) (hEq r (by omega))
      simp only [map_mul, map_sub, map_one, map_natCast, ← coeff_map, map_pow] at hrel
      have hU1 : (r : ZMod 2) * coeff r (U ^ r) = 0 := by
        rw [coeff_U_pow r (by omega) r, show r + r - 1 = 2 * r - 1 by omega, ← Nat.cast_mul,
          ZMod.natCast_eq_zero_iff]
        rcases Nat.even_or_odd' r with ⟨m, hm | hm⟩
        · exact dvd_mul_of_dvd_left ⟨m, hm⟩ _
        · have h := Nat.add_one_mul_choose_eq (4 * m) (2 * m)
          rw [hm, show 2 * (2 * m + 1) - 1 = 4 * m + 1 by omega,
            show (2 * m + 1) * Nat.choose (4 * m + 1) (2 * m + 1) = (4 * m + 1) * Nat.choose (4 * m) (2 * m) by linarith]
          exact dvd_mul_of_dvd_right (by simpa [show 2 * (2 * m) = 4 * m by ring] using even_central (2 * m) (by omega)) _
      have hU2 : coeff r (U ^ (r + 1)) = 0 := by
        rw [coeff_U_pow (r + 1) (by omega) r, show r + (r + 1) - 1 = 2 * r by omega,
          ZMod.natCast_eq_zero_iff]
        exact even_central r (by omega)
      rw [coeff_mk] at hd1 hd2
      change (r : ZMod 2) * coeff r (a ^ r) = ((r : ZMod 2) - 1) * coeff r (a ^ (r + 1)) at hrel
      have hcoef : (r : ZMod 2) * r - ((r : ZMod 2) - 1) * ((r + 1 : ℕ) : ZMod 2) = 1 := by
        push_cast; ring
      have hzero : coeff r a - 1 = 0 := by
        linear_combination (coeff r a - 1) * (-hcoef) - (r : ZMod 2) * hd1 + ((r : ZMod 2) - 1) * hd2 -
          hU1 + ((r : ZMod 2) - 1) * hU2 + hrel
      exact sub_eq_zero.mp hzero

end Hanna241P

namespace Hanna241c2

open PowerSeries

noncomputable def BZ : PowerSeries ℤ := (1 - 2 * X ^ 3) * mk 1

lemma h3 : (3 : (ZMod 3)⟦X⟧) = 0 := by
  rw [← map_ofNat C 3, show (OfNat.ofNat 3 : ZMod 3) = 0 from rfl, map_zero]

lemma dU (R : Type*) [CommRing R] : d⁄dX R (mk 1) = (mk 1) ^ 2 := by
  ext n
  rw [coeff_derivative, show (2:ℕ) = 1 + 1 from rfl, mk_one_pow_eq_mk_choose_add]
  simp [add_comm]

lemma dBZ : d⁄dX ℤ BZ = (-6 * X^2) * mk 1 + (1 - 2*X^3) * (mk 1)^2 := by
  unfold BZ
  have d2 : d⁄dX ℤ (2:ℤ⟦X⟧) = 0 := by rw [← map_ofNat C 2, derivative_C]
  rw [Derivation.leibniz, dU, map_sub, Derivation.leibniz, derivative_pow, d2]
  simp
  ring

lemma lag (f : ℤ⟦X⟧) (n : ℕ) : coeff (n+1) (f^(n+1)) = coeff n (f^n * d⁄dX ℤ f) := by
  have h := coeff_derivative (f^(n+1)) n
  rw [derivative_pow] at h
  simp only [Nat.add_sub_cancel] at h
  have : ((n:ℤ)+1) * coeff n (f^n * d⁄dX ℤ f) = ((n:ℤ)+1) * coeff (n+1) (f^(n+1)) := by
    rw [mul_comm ((n:ℤ)+1) (coeff (n+1) _), ← h, mul_assoc]
    push_cast
    rw [show ((n:ℤ⟦X⟧) + 1) = C ((n:ℤ)+1) by simp, coeff_C_mul]
  have hn : ((n:ℤ)+1) ≠ 0 := by positivity
  exact (mul_left_cancel₀ hn this).symm

lemma map_mk_one {R : Type*} [CommRing R] (f : ℤ →+* R) : map f (mk 1) = mk 1 := by
  ext n; simp [coeff_map]

noncomputable abbrev U3 : (ZMod 3)⟦X⟧ := mk 1
noncomputable abbrev E3 : (ZMod 3)⟦X⟧ →ₐ[ZMod 3] (ZMod 3)⟦X⟧ := expand 3 (by norm_num)
noncomputable def B3 : (ZMod 3)⟦X⟧ := map (Int.castRingHom (ZMod 3)) BZ
noncomputable def V3 : (ZMod 3)⟦X⟧ := (1 + X) * U3

lemma two3 : (1 - 2 * X^3 : (ZMod 3)⟦X⟧) = 1 + X^3 := by linear_combination (-X^3) * h3

lemma B3_eq : B3 = (1 + X^3) * U3 := by
  simp only [B3, BZ, map_mul, map_sub, map_one, map_pow, map_X, map_ofNat, map_mk_one, U3]
  rw [two3]

lemma U3_mul : U3 * (1 - X) = 1 := mk_one_mul_one_sub_eq_one _

lemma EU : E3 U3 * (1 - X^3) = 1 := by
  have := congrArg E3 U3_mul
  rwa [map_mul, map_sub, map_one, expand_X] at this

lemma U3cube : U3^3 = E3 U3 := by
  have hc : U3^3 * (1 - X^3) = 1 := by
    have : (1 - X : (ZMod 3)⟦X⟧)^3 = 1 - X^3 := by linear_combination (X^2 - X) * h3
    rw [← this, ← mul_pow, U3_mul, one_pow]
  linear_combination (-U3^3) * EU + (E3 U3) * hc

lemma B3cube : B3^3 = E3 B3 := by
  rw [B3_eq, mul_pow, U3cube, map_mul, map_add, map_one, map_pow, expand_X]
  congr 1
  linear_combination (X^3 + X^6) * h3

lemma B3decomp : B3 = (1 + X + X^2) * E3 V3 := by
  rw [B3_eq, V3, map_mul, map_add, map_one, expand_X]
  linear_combination (-(1 + X^3)) * U3 * (EU) + (1 + X^3) * (E3 U3) * (1 + X + X^2) * U3_mul

lemma V3_eq : V3 = 1 - X * U3 := by
  unfold V3
  linear_combination U3_mul + (X * U3) * h3

lemma lagV (r : ℕ) : coeff (r+1) (V3 * B3^(r+1)) = 0 := by
  have h := congrArg (Int.castRingHom (ZMod 3)) (lag BZ r)
  rw [← coeff_map, ← coeff_map, (map (Int.castRingHom (ZMod 3))).map_mul,
    (map (Int.castRingHom (ZMod 3))).map_pow, (map (Int.castRingHom (ZMod 3))).map_pow, dBZ] at h
  change coeff (r+1) (B3^(r+1)) = coeff r (B3^r * _) at h
  have hd : map (Int.castRingHom (ZMod 3)) ((-6 * X^2) * mk 1 + (1 - 2*X^3) * (mk 1)^2) = B3 * U3 := by
    simp only [map_mul, map_add, map_sub, map_neg, map_one, map_pow, map_X, map_ofNat, map_mk_one]
    rw [two3, B3_eq]
    linear_combination (-2 * X^2 * U3) * h3
  rw [hd, ← mul_assoc, ← pow_succ] at h
  have h' : coeff (r+1) (X * (B3^(r+1) * U3)) = coeff r (B3^(r+1) * U3) := coeff_succ_X_mul _ _
  rw [V3_eq, show (1 - X*U3) * B3^(r+1) = B3^(r+1) - X * (B3^(r+1) * U3) by ring, map_sub, h', ← h]
  ring

lemma key0 (q : ℕ) : B3^(3*q) = E3 (B3^q) := by rw [pow_mul, B3cube, map_pow]

lemma key1 (q : ℕ) : B3^(3*q+1) = (1 + X + X^2) * E3 (V3 * B3^q) := by
  calc B3^(3*q+1) = B3 * E3 (B3^q) := by rw [pow_succ, key0, mul_comm]
    _ = (1 + X + X^2) * E3 V3 * E3 (B3^q) := by rw [← B3decomp]
    _ = _ := by rw [map_mul]; ring

lemma key2 (q : ℕ) : B3^(3*q+2) = (1 + X + X^2)^2 * E3 (V3^2 * B3^q) := by
  calc B3^(3*q+2) = B3 * B3 * E3 (B3^q) := by
        rw [show 3*q+2 = 3*q + 1 + 1 by ring, pow_succ, pow_succ, key0]; ring
    _ = ((1 + X + X^2) * E3 V3) * ((1 + X + X^2) * E3 V3) * E3 (B3^q) := by rw [← B3decomp]
    _ = _ := by rw [map_mul, map_pow, map_pow]; ring

lemma cXk (k n : ℕ) (G : (ZMod 3)⟦X⟧) :
    coeff n (X^k * E3 G) = if k ≤ n ∧ 3 ∣ (n - k) then coeff ((n-k)/3) G else 0 := by
  rw [coeff_X_pow_mul', coeff_expand]
  by_cases h1 : k ≤ n <;> by_cases h2 : 3 ∣ (n - k) <;> simp [h1, h2]

lemma EB3 (n : ℕ) (hn : 1 < n) :
    (n : ZMod 3) * coeff n (B3^n) = ((n : ZMod 3) - 1) * coeff n (B3^(n+1)) := by
  obtain ⟨q, rfl | rfl | rfl⟩ : ∃ q, n = 3*q ∨ n = 3*q+1 ∨ n = 3*q+2 := ⟨n/3, by omega⟩
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have h0 : ((3 * (p+1) : ℕ) : ZMod 3) = 0 := by
      rw [Nat.cast_mul]; exact mul_eq_zero_of_left rfl _
    rw [h0, key1, show (1 + X + X^2 : (ZMod 3)⟦X⟧) = X^0 + X^1 + X^2 by ring, add_mul, add_mul,
      map_add, map_add, cXk, cXk, cXk, if_pos ⟨by omega, by omega⟩, if_neg (by omega),
      if_neg (by omega), show (3 * (p+1) - 0) / 3 = p + 1 by omega, lagV]
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have h0 : ((3 * (p+1) + 1 : ℕ) : ZMod 3) - 1 = 0 := by
      push_cast; rw [show (3:ZMod 3) = 0 from rfl]; ring
    rw [h0, key1, show (1 + X + X^2 : (ZMod 3)⟦X⟧) = X^0 + X^1 + X^2 by ring, add_mul, add_mul,
      map_add, map_add, cXk, cXk, cXk, if_neg (by omega), if_pos ⟨by omega, by omega⟩,
      if_neg (by omega), show (3 * (p+1) + 1 - 1) / 3 = p + 1 by omega, lagV]
    ring
  · have h1 : coeff (3*q+2) (B3^(3*q+2+1)) = 0 := by
      rw [show 3*q+2+1 = 3*(q+1) by ring, key0, coeff_expand, if_neg (by omega)]
    have h2 : coeff (3*q+2) (B3^(3*q+2)) = 0 := by
      have hp : ∀ G : (ZMod 3)⟦X⟧, (1 + X + X^2 : (ZMod 3)⟦X⟧)^2 * G =
          X^0 * G + C 2 * (X^1 * G) + C 2 * (X^3 * G) + X^4 * G + 3 * (X^2 * G) := by
        intro G; rw [map_ofNat C 2]; ring
      rw [key2, hp, h3, zero_mul, add_zero, map_add, map_add, map_add, coeff_C_mul, coeff_C_mul,
        cXk, cXk, cXk, cXk, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring
    rw [h1, h2]; ring




lemma h4 : (4 : (ZMod 4)⟦X⟧) = 0 := by
  rw [← map_ofNat C 4, show (OfNat.ofNat 4 : ZMod 4) = 0 from rfl, map_zero]

noncomputable def B4 : (ZMod 4)⟦X⟧ := map (Int.castRingHom (ZMod 4)) BZ

lemma B4_eq : B4 = (1 + 2 * X^3) * mk 1 := by
  simp only [B4, BZ, map_mul, map_sub, map_one, map_pow, map_X, map_ofNat, map_mk_one]
  congr 1
  linear_combination (-X^3) * h4

lemma pow4 (m : ℕ) : (1 + 2 * X^3 : (ZMod 4)⟦X⟧)^m = 1 + C (2 * (m : ZMod 4)) * X^3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    simp only [Nat.cast_succ, map_add, map_mul, map_one, map_natCast, map_ofNat]
    linear_combination ((m : (ZMod 4)⟦X⟧) * X^6) * h4

lemma cB4 (d n : ℕ) : coeff n (B4^(d+1)) = ((Nat.choose (d+n) d : ℕ) : ZMod 4) +
    2 * ((d + 1 : ℕ) : ZMod 4) * (if 3 ≤ n then ((Nat.choose (d+(n-3)) d : ℕ) : ZMod 4) else 0) := by
  rw [B4_eq, mul_pow, pow4, mk_one_pow_eq_mk_choose_add, add_mul, one_mul, mul_assoc, map_add,
    coeff_C_mul, coeff_X_pow_mul', coeff_mk]
  split_ifs <;> simp

lemma I2 (k : ℕ) : ((k + 1) * Nat.choose (2*k+5) (k+2) : ℤ) = 2 * (2*k+5) * Nat.choose (2*k+3) (k+3) := by
  have e1 := Nat.add_one_mul_choose_eq (2*k+4) (k+1)
  have e2 := Nat.add_one_mul_choose_eq (2*k+3) k
  have s : Nat.choose (2*k+3) (k+3) = Nat.choose (2*k+3) k := Nat.choose_symm_of_eq_add (by ring)
  rw [s]
  have e1' : ((2*k+5 : ℕ) : ℤ) * Nat.choose (2*k+4) (k+1) = Nat.choose (2*k+5) (k+2) * (k+2 : ℕ) := by
    exact_mod_cast e1
  have e2' : ((2*k+4 : ℕ) : ℤ) * Nat.choose (2*k+3) k = Nat.choose (2*k+4) (k+1) * (k+1 : ℕ) := by
    exact_mod_cast e2
  push_cast at e1' e2'
  have hk : ((k:ℤ) + 2) ≠ 0 := by positivity
  apply mul_left_cancel₀ hk
  linear_combination (-((k:ℤ)+1)) * e1' - (2*(k:ℤ)+5) * e2'

lemma EB4 (n : ℕ) (hn : 1 < n) :
    (n : ZMod 4) * coeff n (B4^n) = ((n : ZMod 4) - 1) * coeff n (B4^(n+1)) := by
  obtain rfl | ⟨k, rfl⟩ : n = 2 ∨ ∃ k, n = k + 3 := by
    rcases Nat.lt_or_ge n 3 with h | h
    · left; omega
    · right; exact ⟨n - 3, by omega⟩
  · rw [cB4 1 2, cB4 2 2]
    simp
    decide
  · rw [show k + 3 = (k + 2) + 1 by ring, cB4 (k+2) (k+2+1), cB4 (k+2+1) (k+2+1), if_pos (by omega),
      if_pos (by omega)]
    have a1 : k + 2 + (k + 2 + 1) = 2*k+5 := by ring
    have a2 : k + 2 + (k + 2 + 1 - 3) = 2*k+2 := by omega
    have a3 : k + 2 + 1 + (k + 2 + 1) = 2*k+6 := by ring
    have a4 : k + 2 + 1 + (k + 2 + 1 - 3) = 2*k+3 := by omega
    rw [a1, a2, a3, a4]
    have hC2 : Nat.choose (2*k+6) (k+2+1) = 2 * Nat.choose (2*k+5) (k+2) := by
      rw [show 2*k+6 = (2*k+5)+1 by ring, Nat.choose_succ_succ,
        Nat.choose_symm_of_eq_add (show 2*k+5 = (k+2+1) + (k+2) by ring)]
      ring
    have hD : Nat.choose (2*k+3) (k+3) = Nat.choose (2*k+2) (k+2) + Nat.choose (2*k+2) (k+3) := by
      rw [show 2*k+3 = (2*k+2)+1 by ring, Nat.choose_succ_succ]
    have hI2 := congrArg (Int.cast : ℤ → ZMod 4) (I2 k)
    push_cast at hI2
    have hpar : 2 * ((k:ZMod 4) + 3)^2 * (Nat.choose (2*k+2) (k+3) : ZMod 4) = 0 := by
      rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
      · have ho := Nat.add_one_mul_choose_eq (4*i+1) (2*i+2)
        rw [show 2*(2*i)+2 = 4*i+2 by ring, show 2*i+3 = 2*i+2+1 by ring]
        rw [show 4*i+1+1 = 4*i+2 by ring] at ho
        have ho' := congrArg (Nat.cast : ℕ → ZMod 4) ho
        push_cast at ho' ⊢
        have h4' : (4 : ZMod 4) = 0 := rfl
        linear_combination (-2 * (2 * (i : ZMod 4) + 3)) * ho' +
          ((2 * (i : ZMod 4) + 3) * (2 * i + 1) * Nat.choose (4*i+1) (2*i+2)) * h4'
      · have h4' : (4 : ZMod 4) = 0 := rfl
        push_cast
        linear_combination (2 * ((i:ZMod 4)+2)^2 * Nat.choose (2*(2*i+1)+2) (2*i+1+3)) * h4'
    rw [hC2, show k+2+1 = k+3 from rfl, hD]
    rw [hD] at hI2
    push_cast at hI2 ⊢
    have h4' : (4 : ZMod 4) = 0 := rfl
    linear_combination (-hI2) - hpar - ((k:ZMod 4) + 2) * (Nat.choose (2*k+2) (k+2) + Nat.choose (2*k+2) (k+3) : ZMod 4) * h4'

lemma agree {R : Type*} [CommRing R] (a b : R⟦X⟧) (ha0 : constantCoeff a = 1)
    (hb0 : constantCoeff b = 1) (h1 : coeff 1 a = coeff 1 b)
    (hEa : ∀ n : ℕ, 1 < n → (n : R) * coeff n (a ^ n) = ((n : R) - 1) * coeff n (a ^ (n + 1)))
    (hEb : ∀ n : ℕ, 1 < n → (n : R) * coeff n (b ^ n) = ((n : R) - 1) * coeff n (b ^ (n + 1))) :
    ∀ k : ℕ, coeff k a = coeff k b := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | j
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, ha0, hb0]
    · exact h1
    · set r := j + 2
      have hagree : ∀ t < r, coeff t a = coeff t b := fun t ht => ih t ht
      have hd1 := Hanna241P.coeff_pow_diff a b r r ha0 hagree (by omega)
      have hd2 := Hanna241P.coeff_pow_diff a b r (r + 1) ha0 hagree (by omega)
      push_cast at hd2
      have e1 := hEa r (by omega)
      have e2 := hEb r (by omega)
      have : coeff r a - coeff r b = 0 := by
        linear_combination e1 - e2 - (r : R) * hd1 + ((r : R) - 1) * hd2
      exact sub_eq_zero.mp this

lemma BZ_coeff (n : ℕ) : coeff n BZ = if 3 ≤ n then -1 else 1 := by
  unfold BZ
  rw [sub_mul, one_mul, mul_assoc, map_sub, ← map_ofNat C 2, coeff_C_mul, coeff_X_pow_mul',
    coeff_mk]
  split_ifs <;> norm_num

lemma BZ0 : constantCoeff BZ = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, BZ_coeff]; simp

lemma BZ1 : coeff 1 BZ = 1 := by rw [BZ_coeff]; simp

lemma modq (q : ℕ) (A : ℤ⟦X⟧) (hA0 : constantCoeff A = 1) (hA1 : coeff 1 A = 1)
    (hEq : ∀ n : ℕ, 1 < n →
      (n : ℤ) * coeff n (A ^ n) = ((n : ℤ) - 1) * coeff n (A ^ (n + 1)))
    (hEb : ∀ n : ℕ, 1 < n →
      (n : ZMod q) * coeff n ((map (Int.castRingHom (ZMod q)) BZ) ^ n) =
        ((n : ZMod q) - 1) * coeff n ((map (Int.castRingHom (ZMod q)) BZ) ^ (n + 1))) (n : ℕ) :
    ((coeff n A : ℤ) : ZMod q) = ((coeff n BZ : ℤ) : ZMod q) := by
  have key := agree (map (Int.castRingHom (ZMod q)) A) (map (Int.castRingHom (ZMod q)) BZ)
    (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hA0, map_one])
    (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      BZ0, map_one])
    (by rw [coeff_map, coeff_map, hA1, BZ1])
    (fun m hm => by
      have hrel := congrArg (Int.castRingHom (ZMod q)) (hEq m hm)
      simp only [map_mul, map_sub, map_one, map_natCast, ← coeff_map, map_pow] at hrel
      exact hrel)
    hEb n
  rw [coeff_map, coeff_map] at key
  exact key

lemma mod3 (A : ℤ⟦X⟧) (hA0 : constantCoeff A = 1) (hA1 : coeff 1 A = 1)
    (hEq : ∀ n : ℕ, 1 < n →
      (n : ℤ) * coeff n (A ^ n) = ((n : ℤ) - 1) * coeff n (A ^ (n + 1))) (n : ℕ) (hn : 2 < n) :
    coeff n A % 3 = 2 := by
  have h := modq 3 A hA0 hA1 hEq (fun m hm => EB3 m hm) n
  rw [BZ_coeff, if_pos (by omega)] at h
  have := (ZMod.intCast_eq_intCast_iff' _ _ 3).mp h
  simpa using this

lemma mod4 (A : ℤ⟦X⟧) (hA0 : constantCoeff A = 1) (hA1 : coeff 1 A = 1)
    (hEq : ∀ n : ℕ, 1 < n →
      (n : ℤ) * coeff n (A ^ n) = ((n : ℤ) - 1) * coeff n (A ^ (n + 1))) (n : ℕ) (hn : 2 < n) :
    coeff n A % 4 = 3 := by
  have h := modq 4 A hA0 hA1 hEq (fun m hm => EB4 m hm) n
  rw [BZ_coeff, if_pos (by omega)] at h
  have := (ZMod.intCast_eq_intCast_iff' _ _ 4).mp h
  simpa using this

/-! Existence. -/

noncomputable def tau (r : ℕ) (f : ℤ⟦X⟧) : ℤ :=
  ((r : ℤ) - 1) * coeff r (f ^ (r + 1)) - (r : ℤ) * coeff r (f ^ r)

noncomputable def Q : ℕ → ℤ⟦X⟧
  | 0 => 1 + X
  | k + 1 => Q k + C (tau (k + 2) (Q k)) * X ^ (k + 2)

lemma Q_succ (k j : ℕ) : coeff j (Q (k + 1)) = coeff j (Q k) + if j = k + 2 then tau (k + 2) (Q k) else 0 := by
  rw [Q, map_add, coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp

lemma Q_high (k j : ℕ) (h : k + 2 ≤ j) : coeff j (Q k) = 0 := by
  induction k generalizing j with
  | zero =>
    rw [Q, map_add, coeff_one, coeff_X, if_neg (by omega), if_neg (by omega), add_zero]
  | succ k ih =>
    rw [Q_succ, ih j (by omega), if_neg (by omega), add_zero]

lemma Q_stable (j k l : ℕ) (h : j ≤ k + 1) : coeff j (Q (k + l)) = coeff j (Q k) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [← add_assoc, Q_succ, if_neg (by omega), add_zero, ih]

noncomputable def Asol : ℤ⟦X⟧ := mk fun n => coeff n (Q n)

lemma Asol_coeff (k j : ℕ) (h : j ≤ k + 1) : coeff j Asol = coeff j (Q k) := by
  rw [Asol, coeff_mk]
  rcases Nat.lt_or_ge j (k + 1) with h' | h'
  · have := Q_stable j j (k - j) (by omega)
    rw [show j + (k - j) = k by omega] at this
    exact this.symm
  · obtain rfl : j = k + 1 := by omega
    rw [Q_succ, if_neg (by omega), add_zero]

lemma Q_zero_coeff (k : ℕ) : constantCoeff (Q k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  have := Q_stable 0 0 k (by omega)
  rw [zero_add] at this
  rw [this, Q]; simp

lemma existence : ∃ A : PowerSeries ℤ,
      PowerSeries.constantCoeff A = 1 ∧
      PowerSeries.coeff 1 A = 1 ∧
      (∀ n : ℕ, 1 < n →
        (n : ℤ) * PowerSeries.coeff n (A ^ n) =
        ((n : ℤ) - 1) * PowerSeries.coeff n (A ^ (n + 1))) := by
  have hA0 : constantCoeff Asol = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, Asol_coeff 0 0 (by omega),
      coeff_zero_eq_constantCoeff_apply, Q_zero_coeff]
  refine ⟨Asol, hA0, ?_, ?_⟩
  · rw [Asol_coeff 0 1 (by omega), Q]; simp
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    set r := k + 2
    have hAg : ∀ t < r, coeff t Asol = coeff t (Q (k + 1)) :=
      fun t ht => Asol_coeff (k + 1) t (by omega)
    have hgf : ∀ t < r, coeff t (Q (k + 1)) = coeff t (Q k) := fun t ht => by
      rw [Q_succ, if_neg (by omega), add_zero]
    have hr : coeff r Asol = coeff r (Q (k + 1)) := Asol_coeff (k + 1) r (by omega)
    have hg : coeff r (Q (k + 1)) = tau r (Q k) := by
      rw [Q_succ, if_pos rfl, Q_high k r (by omega), zero_add]
    have a1 := Hanna241P.coeff_pow_diff Asol (Q (k + 1)) r r hA0 hAg (by omega)
    have a2 := Hanna241P.coeff_pow_diff Asol (Q (k + 1)) r (r + 1) hA0 hAg (by omega)
    have b1 := Hanna241P.coeff_pow_diff (Q (k + 1)) (Q k) r r (Q_zero_coeff _) hgf (by omega)
    have b2 := Hanna241P.coeff_pow_diff (Q (k + 1)) (Q k) r (r + 1) (Q_zero_coeff _) hgf
      (by omega)
    rw [hr, sub_self, mul_zero] at a1 a2
    rw [hg, Q_high k r (by omega), sub_zero] at b1 b2
    push_cast at a2 b2
    unfold tau at b1 b2
    linear_combination (r : ℤ) * a1 - ((r : ℤ) - 1) * a2 + (r : ℤ) * b1 - ((r : ℤ) - 1) * b2

end Hanna241c2

theorem OMA.solution : type_of% @OMA.S_oeis_a397241_c2.main :=
  ⟨Hanna241P.parent_main, Hanna241c2.mod3, Hanna241c2.mod4, Hanna241c2.existence⟩
