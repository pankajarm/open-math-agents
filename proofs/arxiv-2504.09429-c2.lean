import OMAStatements.S_arxiv_2504_09429_c2
import Mathlib

namespace KB0P2504

open OMA.S_arxiv_2504_09429_c2

theorem coeff_one_sub_four_X_mul {R : Type} [CommRing R] (g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((1 - 4 * PowerSeries.X) * g) =
      PowerSeries.coeff (n + 1) g - 4 * PowerSeries.coeff n g := by
  have h4 : (4 : PowerSeries R) = PowerSeries.C (4 : R) := (map_ofNat PowerSeries.C 4).symm
  rw [sub_mul, one_mul, mul_assoc, h4, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul]

theorem coeff_zero_one_sub_four_X_mul {R : Type} [CommRing R] (g : PowerSeries R) :
    PowerSeries.coeff 0 ((1 - 4 * PowerSeries.X) * g) = PowerSeries.coeff 0 g := by
  have h4 : (4 : PowerSeries R) = PowerSeries.C (4 : R) := (map_ofNat PowerSeries.C 4).symm
  rw [sub_mul, one_mul, mul_assoc, h4, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero]

theorem ode : (1 - 4 * PowerSeries.X) * PowerSeries.derivative ℤ (cbSeries ℤ) =
    2 * cbSeries ℤ := by
  have h2 : (2 : PowerSeries ℤ) = PowerSeries.C (2 : ℤ) := (map_ofNat PowerSeries.C 2).symm
  ext n
  rw [h2, PowerSeries.coeff_C_mul]
  rcases n with _ | n
  · rw [coeff_zero_one_sub_four_X_mul, PowerSeries.coeff_derivative]
    simp [cbSeries, Nat.centralBinom]
  · rw [coeff_one_sub_four_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
    simp only [cbSeries, PowerSeries.coeff_mk]
    have h := Nat.succ_mul_centralBinom_succ (n + 1)
    have h' : ((n + 1 + 1 : ℕ) : ℤ) * ((n + 1 + 1).centralBinom : ℤ) =
        2 * (2 * ((n + 1 : ℕ) : ℤ) + 1) * ((n + 1).centralBinom : ℤ) := by exact_mod_cast h
    push_cast at h' ⊢
    linear_combination h'

theorem sq_eq_int : (1 - 4 * PowerSeries.X) * cbSeries ℤ ^ 2 = 1 := by
  apply PowerSeries.derivative.ext
  · rw [Derivation.leibniz, PowerSeries.derivative_pow, smul_eq_mul, smul_eq_mul,
      map_sub, PowerSeries.derivative_one]
    have hX : PowerSeries.derivative ℤ (4 * PowerSeries.X) = 4 := by
      have h4 : (4 : PowerSeries ℤ) = PowerSeries.C (4 : ℤ) := (map_ofNat PowerSeries.C 4).symm
      rw [h4, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
      simp
    rw [hX]
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    have := ode
    linear_combination (2 * cbSeries ℤ) * this
  · simp [cbSeries]

theorem map_cb (p : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod p)) (cbSeries ℤ) = cbSeries (ZMod p) := by
  ext n
  simp [cbSeries]

theorem sq_eq (p : ℕ) : (1 - 4 * PowerSeries.X) * cbSeries (ZMod p) ^ 2 = 1 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod p))) sq_eq_int
  have e4 : PowerSeries.map (Int.castRingHom (ZMod p)) (4 : PowerSeries ℤ) = 4 := by
    rw [show (4 : PowerSeries ℤ) = PowerSeries.C 4 from (map_ofNat _ 4).symm, PowerSeries.map_C,
      map_ofNat, map_ofNat]
  rw [map_mul, map_pow, map_cb, map_sub, map_one, map_mul, PowerSeries.map_X, e4] at h
  exact h

end KB0P2504

open OMA.S_arxiv_2504_09429_c2 KB0P2504 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_09429_c2.main := by
  refine ⟨ode, fun p hp hp2 => ⟨sq_eq p, ?_⟩⟩
  have := Fact.mk hp
  intro P Q hPQ
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro h
    have : ((4 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have h2 : p ∣ 2 ^ 2 := by norm_num; exact this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
  -- Q² = (1 - 4X) P² as polynomials
  have hpoly : Q ^ 2 = (Polynomial.C (-4) * Polynomial.X + Polynomial.C 1) * P ^ 2 := by
    apply Polynomial.coe_injective (ZMod p)
    have e : (PowerSeries.C (-4) * PowerSeries.X + PowerSeries.C 1 : PowerSeries (ZMod p)) =
        1 - 4 * PowerSeries.X := by
      rw [map_neg, map_one, show PowerSeries.C (4 : ZMod p) = 4 from map_ofNat _ 4]; ring
    push_cast
    rw [e, ← hPQ]
    calc (Q : PowerSeries (ZMod p)) ^ 2
        = (Q : PowerSeries (ZMod p)) ^ 2 * ((1 - 4 * PowerSeries.X) * cbSeries (ZMod p) ^ 2) := by
          rw [sq_eq, mul_one]
      _ = (1 - 4 * PowerSeries.X) * ((Q : PowerSeries (ZMod p)) * cbSeries (ZMod p)) ^ 2 := by
          ring
  by_cases hP : P = 0
  · subst hP
    simp at hpoly
    exact ⟨hpoly, rfl⟩
  · exfalso
    have hL : (Polynomial.C (-4) * Polynomial.X + Polynomial.C (1 : ZMod p)).natDegree = 1 :=
      Polynomial.natDegree_linear (neg_ne_zero.mpr h4)
    have hLne : (Polynomial.C (-4) * Polynomial.X + Polynomial.C (1 : ZMod p)) ≠ 0 := by
      intro h; rw [h] at hL; simp at hL
    have hd := congrArg Polynomial.natDegree hpoly
    rw [Polynomial.natDegree_mul hLne (pow_ne_zero 2 hP), Polynomial.natDegree_pow,
      Polynomial.natDegree_pow, hL] at hd
    omega
