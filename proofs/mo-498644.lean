import OMAStatements.S_mo_498644
import Mathlib

namespace OMA.W267

open Polynomial IntermediateField

theorem capelli_roots (n : ℕ) (hn0 : 0 < n) (K : Type) [Field K]
    (hK : ∀ m : ℕ, 0 < m → ∃ ζ : K, IsPrimitiveRoot ζ m)
    (c : K) (ha : ∀ p : ℕ, p.Prime → p ∣ n → ∀ b : K, b ^ p ≠ c) :
    Irreducible (X ^ n - C c) := by
  induction n using induction_on_primes generalizing K c with
  | zero => exact absurd hn0 (lt_irrefl 0)
  | one => simpa using irreducible_X_sub_C c
  | prime_mul p n hp IH =>
    rw [mul_comm]
    apply X_pow_mul_sub_C_irreducible
      (X_pow_sub_C_irreducible_of_prime hp (ha p hp (dvd_mul_right _ _)))
    intro E _ _ x hx
    have : IsIntegral K x := not_not.mp fun h ↦ by
      simpa only [degree_zero, degree_X_pow_sub_C hp.pos,
        WithBot.natCast_ne_bot] using congr_arg degree (hx.symm.trans (dif_neg h))
    have hn : 0 < n := Nat.pos_of_mul_pos_left hn0
    apply IH hn
    · intro m hm
      obtain ⟨ζ, hζ⟩ := hK m hm
      exact ⟨_, hζ.map_of_injective (algebraMap K _).injective⟩
    intro q hq hqn b hb
    have hN : (Algebra.norm K b) ^ q = (-1) ^ p * -c := by
      rw [← map_pow, hb, ← adjoin.powerBasis_gen this,
        Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
      simp [minpoly_gen, hx, hp.ne_zero.symm]
    obtain ⟨η, hη⟩ := hK (2 * q) (by have := hq.pos; omega)
    have hηq : η ^ q = -1 := by
      have h1 : η ^ q * η ^ q = 1 := by rw [← pow_add, ← two_mul, hη.pow_eq_one]
      rcases mul_self_eq_one_iff.mp h1 with h | h
      · exact absurd h (hη.pow_ne_one_of_pos_of_lt hq.ne_zero (by have := hq.pos; omega))
      · exact h
    apply ha q hq (dvd_mul_of_dvd_right hqn p) (η ^ (p + 1) * Algebra.norm K b)
    rw [mul_pow, hN, ← pow_mul, mul_comm (p + 1) q, pow_mul, hηq]
    have e : ((-1 : K)) ^ p * (-1) ^ p = 1 := by rw [← mul_pow]; simp
    linear_combination c * e

theorem laurent_irred (K : Type) [Field K] (P : K[X]) (hP : Irreducible P)
    (h0 : P.eval 0 ≠ 0) : Irreducible (Polynomial.toLaurent P) := by
  have hprime : Prime P := hP.prime
  have hPne : P ≠ 0 := hprime.ne_zero
  have hI : (Ideal.span {P}).IsPrime := (Ideal.span_singleton_prime hPne).mpr hprime
  have hd : Disjoint ((Submonoid.powers (X : K[X])) : Set K[X]) ↑(Ideal.span {P}) := by
    rw [Set.disjoint_left]
    rintro y ⟨k, rfl⟩ hy
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hy
    have hX : P ∣ X := hprime.dvd_of_dvd_pow hy
    obtain ⟨Q, hQ⟩ := hX
    have he := congrArg (Polynomial.eval 0) hQ
    simp only [eval_X, eval_mul] at he
    have hQ0 : Q.eval 0 = 0 := by
      rcases mul_eq_zero.mp he.symm with h | h
      · exact absurd h h0
      · exact h
    have hXQ : X ∣ Q := by rw [X_dvd_iff, coeff_zero_eq_eval_zero]; exact hQ0
    obtain ⟨R, rfl⟩ := hXQ
    have : X * (P * R) = X * 1 := by rw [mul_one]; nth_rewrite 2 [hQ]; ring
    have h1 : P * R = 1 := mul_left_cancel₀ X_ne_zero this
    exact hprime.not_isUnit (isUnit_iff_exists_inv.mpr ⟨R, h1⟩)
  have hmap := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (X : K[X]))
    (LaurentPolynomial K) (Ideal.span {P}) hI hd
  rw [Ideal.map_span, Set.image_singleton] at hmap
  have hne : algebraMap K[X] (LaurentPolynomial K) P ≠ 0 := by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent]
    exact (Polynomial.toLaurent_ne_zero).mpr hPne
  have := ((Ideal.span_singleton_prime hne).mp hmap).irreducible
  rwa [LaurentPolynomial.algebraMap_eq_toLaurent] at this

end OMA.W267

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_498644.main := by
  intro K _ _ hK a ha n hn
  have ha0 : a ≠ 0 := by
    intro h; exact ha 0 2 le_rfl (by rw [h]; ring)
  have hirr : Irreducible (X ^ n - C a⁻¹ : K[X]) := by
    apply OMA.W267.capelli_roots n hn K hK
    intro p hp _ b hb
    apply ha b⁻¹ p hp.two_le
    rw [inv_pow, hb, inv_inv]
  have hP : Irreducible ((1 : K[X]) - C a * X ^ n) := by
    have heq : (1 : K[X]) - C a * X ^ n = C (-a) * (X ^ n - C a⁻¹) := by
      rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ ha0, C_neg, C_neg, C_1]; ring
    rw [heq, irreducible_isUnit_mul (Polynomial.isUnit_C.mpr (by simpa using ha0))]
    exact hirr
  have h0 : ((1 : K[X]) - C a * X ^ n).eval 0 ≠ 0 := by
    simp [zero_pow (by omega : n ≠ 0)]
  have := OMA.W267.laurent_irred K _ hP h0
  have ht : Polynomial.toLaurent ((1 : K[X]) - C a * X ^ n) =
      1 - LaurentPolynomial.C a * LaurentPolynomial.T (n : ℤ) := by
    simp [Polynomial.toLaurent_X_pow]
  rwa [ht] at this
