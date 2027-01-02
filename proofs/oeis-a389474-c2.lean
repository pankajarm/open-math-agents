import OMAStatements.S_oeis_a389474_c2
import Mathlib

/-!
Proof of the completing edition of A389474. Part (i) is the proof on upstream main
(proofs/oeis-a389474.lean, from the shorter-proof PR #180571 by @V16-git), copied with renamed
namespaces. Part (ii) reduces mod 3 and uses that cubing a power series over ZMod 3 is the
substitution x -> x^3.
-/

namespace OeisA389474C2

open PowerSeries

theorem part_one : ∀ (A : PowerSeries ℤ),
    PowerSeries.constantCoeff A = 0 →
    PowerSeries.coeff 1 A = 1 →
    PowerSeries.subst (PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 + 2 * A ^ 2) A = 3 * A ^ 2 →
    ∀ n : ℕ, 3 < n → (9 : ℤ) ∣ PowerSeries.coeff n (A ^ 2) := by
  intro A h0 h1 h n hn
  generalize hBdef : X ^ 2 + 2 * X ^ 3 + 2 * A ^ 2 = B at h
  have hB0 : constantCoeff B = 0 := by simp [← hBdef, h0]
  have hsB : HasSubst B := HasSubst.of_constantCoeff_zero' hB0
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : PowerSeries ℤ, A = X + X ^ 2 * A₂ := by
    refine ⟨mk fun k => coeff (k + 2) A, ?_⟩
    ext k
    rw [map_add, coeff_X_pow_mul', coeff_X]
    rcases k with _ | _ | k
    · simp [h0]
    · simp [h1]
    · simp
  nth_rw 1 [hA₂] at h
  rw [subst_add hsB, subst_mul hsB, subst_pow hsB, subst_X hsB] at h
  generalize (subst B A₂ : PowerSeries ℤ) = Q at h
  have hmod : ∀ k, (3 : ℤ) ∣ coeff k B := by
    have e1 := congrArg (map (Int.castRingHom (ZMod 3))) (by linear_combination (-3) * hBdef - 2 * h :
      B = 3 * (X ^ 2 + 2 * X ^ 3) + 2 * B ^ 2 * Q)
    simp only [map_add, map_mul, map_pow, map_ofNat] at e1
    rw [← map_ofNat C 3, show (3 : ZMod 3) = 0 from rfl, map_zero, zero_mul, zero_add] at e1
    have hc : constantCoeff (map (Int.castRingHom (ZMod 3)) B) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hB0,
        map_zero]
    have e3 := (IsUnit.mul_left_eq_zero (isUnit_iff_constantCoeff.2 (by simp [hc]) :
      IsUnit (1 - 2 * map (Int.castRingHom (ZMod 3)) B * map (Int.castRingHom (ZMod 3)) Q))).1
      (by linear_combination e1)
    intro k
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (coeff k B) 3).1
      (by simpa using congrArg (coeff k) e3)
  obtain ⟨B', hB'⟩ : ∃ B' : PowerSeries ℤ, B = C (3 : ℤ) * B' := by
    refine ⟨mk fun k => coeff k B / 3, ?_⟩
    ext k
    rw [coeff_C_mul, coeff_mk, Int.mul_ediv_cancel' (hmod k)]
  rw [show A ^ 2 = X ^ 2 + X ^ 3 + X ^ 3 + B ^ 2 * Q by linear_combination (-1) * hBdef - h, hB',
    mul_pow, ← map_pow, mul_assoc, map_add, coeff_C_mul]
  simp [coeff_X_pow, show n ≠ 2 by omega, show n ≠ 3 by omega]

/-- Cubing a polynomial over `ZMod 3` is the substitution `x ↦ x^3`, read coefficientwise. -/
theorem coeff_poly_cube (p : Polynomial (ZMod 3)) (n : ℕ) :
    coeff n ((p : PowerSeries (ZMod 3)) ^ 3) = if 3 ∣ n then p.coeff (n / 3) else 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [← Polynomial.coe_pow, Polynomial.coeff_coe, ← ZMod.expand_card, Polynomial.coeff_expand
    (by norm_num : 0 < 3)]

/-- Over `ZMod 3`, every power series satisfies `g ^ 3 = g (x ^ 3)`. -/
theorem cube_eq_expand (g : PowerSeries (ZMod 3)) :
    g ^ 3 = expand 3 (by norm_num) g := by
  ext n
  set p := trunc (n + 1) g with hp
  obtain ⟨h, hh⟩ : ∃ h : PowerSeries (ZMod 3), g = X ^ (n + 1) * h + (p : PowerSeries (ZMod 3)) :=
    ⟨_, eq_X_pow_mul_shift_add_trunc (n + 1) g⟩
  have hdiff : g ^ 3 = X ^ (n + 1) * (h * (g ^ 2 + g * (p : PowerSeries (ZMod 3)) + (p : PowerSeries (ZMod 3)) ^ 2))
      + (p : PowerSeries (ZMod 3)) ^ 3 := by
    have : g - (p : PowerSeries (ZMod 3)) = X ^ (n + 1) * h := by rw [hh]; ring
    linear_combination (g ^ 2 + g * (p : PowerSeries (ZMod 3)) + (p : PowerSeries (ZMod 3)) ^ 2) * this
  rw [hdiff, map_add, coeff_X_pow_mul', if_neg (by omega), zero_add, coeff_poly_cube, coeff_expand]
  split_ifs with h3
  · rw [hp, coeff_trunc, if_pos (by omega)]
  · rfl

theorem part_two : ∀ (A : PowerSeries ℤ),
    PowerSeries.constantCoeff A = 0 →
    PowerSeries.coeff 1 A = 1 →
    PowerSeries.subst (PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 + 2 * A ^ 2) A = 3 * A ^ 2 →
    ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      (3 : ℤ) ∣ PowerSeries.coeff n (A ^ (3 * k) - (PowerSeries.subst (PowerSeries.X ^ 3) A) ^ k) := by
  intro A _ _ _ n k _ _
  have key : map (Int.castRingHom (ZMod 3))
      (A ^ (3 * k) - (subst (X ^ 3) A : PowerSeries ℤ) ^ k) = 0 := by
    rw [← expand_apply 3 (by norm_num), map_sub, map_pow, map_pow, map_expand, pow_mul,
      cube_eq_expand, sub_self]
  have := congrArg (coeff n) key
  rw [coeff_map, map_zero] at this
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (by simpa using this)

end OeisA389474C2

theorem OMA.solution : type_of% @OMA.S_oeis_a389474_c2.main :=
  ⟨OeisA389474C2.part_one, OeisA389474C2.part_two⟩
