import OMAStatements.S_mo_226810
import Mathlib

namespace W21mo226810

open OMA.S_mo_226810 LaurentPolynomial

noncomputable def evA (k : Type) [CommRing k] (R : Type) [CommRing R] [Algebra k R] (x : Rˣ) :
    LaurentPolynomial k →ₐ[k] R :=
  { LaurentPolynomial.eval₂ (algebraMap k R) x with
    commutes' := fun r => by
      show LaurentPolynomial.eval₂ (algebraMap k R) x (algebraMap k _ r) = _
      rw [← LaurentPolynomial.C_eq_algebraMap, eval₂_C] }

lemma evA_apply (k : Type) [CommRing k] (R : Type) [CommRing R] [Algebra k R] (x : Rˣ)
    (p : LaurentPolynomial k) : evA k R x p = LaurentPolynomial.eval₂ (algebraMap k R) x p := rfl

noncomputable def tau (k : Type) [CommRing k] : (LaurentPolynomial k)ˣ :=
  ⟨T 1, T (-1), by rw [← T_add, add_neg_cancel, T_zero], by rw [← T_add, neg_add_cancel, T_zero]⟩

lemma evA_tau (k : Type) [CommRing k] (R : Type) [CommRing R] [Algebra k R] (x : Rˣ) :
    Units.map (evA k R x).toMonoidHom (tau k) = x := by
  ext
  simp [evA_apply, tau]

lemma tau_zpow (k : Type) [CommRing k] (n : ℤ) :
    ((tau k ^ n : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) = T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    show T (i:ℤ) * T 1 = T ((i:ℤ) + 1)
    rw [← T_add]
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    show T (-(i:ℤ)) * T (-1) = T (-(i:ℤ) - 1)
    rw [← T_add, sub_eq_add_neg]

lemma units_laurent (k : Type) [CommRing k] [IsDomain k] (u : (LaurentPolynomial k)ˣ) :
    ∃ c : k, ∃ n : ℤ, (u : LaurentPolynomial k) = C c * T n := by
  obtain ⟨a, p, hp⟩ := exists_T_pow (u : LaurentPolynomial k)
  obtain ⟨b, q, hq⟩ := exists_T_pow ((u⁻¹ : (LaurentPolynomial k)ˣ) : LaurentPolynomial k)
  have hpq : p * q = Polynomial.X ^ (a + b) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow]
    have e1 : (u : LaurentPolynomial k) * ((u⁻¹ : (LaurentPolynomial k)ˣ) : LaurentPolynomial k)
        = 1 := Units.mul_inv u
    calc (u : LaurentPolynomial k) * T a *
          (((u⁻¹ : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) * T b)
        = ((u : LaurentPolynomial k) * ((u⁻¹ : (LaurentPolynomial k)ˣ) : LaurentPolynomial k))
          * (T a * T b) := by ring
      _ = T ((a + b : ℕ) : ℤ) := by rw [e1, one_mul, ← T_add]; push_cast; rfl
  have hdvd : p ∣ Polynomial.X ^ (a + b) := ⟨q, hpq.symm⟩
  obtain ⟨i, _, ⟨w, hw⟩⟩ := (dvd_prime_pow Polynomial.prime_X _).1 hdvd
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.1 (w⁻¹).isUnit
  have hp' : p = Polynomial.X ^ i * Polynomial.C c := by
    rw [hc, ← hw, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨c, (i : ℤ) - a, ?_⟩
  have h1 : (u : LaurentPolynomial k) * T a = C c * T i := by
    rw [← hp, hp', map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C, mul_comm]
  calc (u : LaurentPolynomial k) = (u : LaurentPolynomial k) * T a * T (-a) := by
        rw [mul_assoc, ← T_add]; simp
    _ = C c * T i * T (-a) := by rw [h1]
    _ = C c * T ((i:ℤ) - a) := by rw [mul_assoc, ← T_add, sub_eq_add_neg]

lemma part3 (k : Type) [CommRing k] [IsDomain k]
    (ξ : ∀ (R : Type) [CommRing R] [Algebra k R], Rˣ →* Rˣ) (hξ : IsAlgChar k ξ) :
    ∃! n : ℤ, ∀ (R : Type) [CommRing R] [Algebra k R] (x : Rˣ), ξ R x = x ^ n := by
  obtain ⟨c, n, hcn⟩ := units_laurent k (ξ (LaurentPolynomial k) (tau k))
  have key : ∀ (R : Type) [CommRing R] [Algebra k R] (x : Rˣ),
      (ξ R x : R) = algebraMap k R c * ((x ^ n : Rˣ) : R) := by
    intro R _ _ x
    have h := hξ (LaurentPolynomial k) R (evA k R x) (tau k)
    rw [evA_tau] at h
    rw [h, Units.coe_map, hcn]
    show LaurentPolynomial.eval₂ (algebraMap k R) x (C c * T n) = _
    rw [eval₂_C_mul_T]
  have hc : c = 1 := by
    have h := key k 1
    simp at h
    exact h.symm
  have hall : ∀ (R : Type) [CommRing R] [Algebra k R] (x : Rˣ), ξ R x = x ^ n := by
    intro R _ _ x
    exact Units.ext (by rw [key, hc, map_one, one_mul])
  refine ⟨n, hall, ?_⟩
  intro m hm
  have h1 := hm (LaurentPolynomial k) (tau k)
  rw [hall] at h1
  have h3 := congrArg Units.val h1
  rw [tau_zpow, tau_zpow] at h3
  have h4 : (AddMonoidAlgebra.single n (1:k) : LaurentPolynomial k) = AddMonoidAlgebra.single m 1 := h3
  exact ((AddMonoidAlgebra.single_left_inj (one_ne_zero (α := k))).1 h4).symm

lemma n_eq_one {n : ℤ} (h : (2:ℂ) ^ n = 2) : n = 1 := by
  have h0 : (((2:ℝ) ^ n : ℝ) : ℂ) = ((2:ℝ) : ℂ) := by
    rw [Complex.ofReal_zpow]; push_cast; exact h
  have h' : ((2:ℝ) ^ n : ℝ) = (2:ℝ) := Complex.ofReal_inj.1 h0
  exact zpow_right_injective₀ (a := (2:ℝ)) (by norm_num) (by norm_num) (h'.trans (zpow_one 2).symm)

end W21mo226810

open W21mo226810 in
theorem OMA.solution : type_of% @OMA.S_mo_226810.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k A _ _ _ ξ
    constructor
    · intro hnat
      refine ⟨ξ A (AlgHom.id k A), fun R _ _ φ => ?_, fun v hv => ?_⟩
      · have := hnat A R φ (AlgHom.id k A)
        rwa [AlgHom.comp_id] at this
      · have := hv A (AlgHom.id k A)
        rw [this]; ext; simp
    · rintro ⟨u, hu, _⟩
      intro R S _ _ _ _ f φ
      rw [hu S (f.comp φ), hu R φ]
      ext; simp
  · intro k _ n R S _ _ _ _ f x
    simp only [OMA.S_mo_226810.powChar, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [map_zpow]
  · intro k _ _ ξ hξ
    exact part3 k ξ hξ
  · rintro ⟨ξ, hξ, hconj⟩
    obtain ⟨n, hn, _⟩ := part3 ℂ ξ hξ
    have h2 := hn ℂ (Units.mk0 2 two_ne_zero)
    rw [hconj] at h2
    have h2' := congrArg Units.val h2
    simp [map_ofNat] at h2'
    have hn1 : n = 1 := n_eq_one h2'.symm
    subst hn1
    have hi := hn ℂ (Units.mk0 Complex.I Complex.I_ne_zero)
    rw [hconj] at hi
    have hi' := congrArg Units.val hi
    simp at hi'
    have : Complex.I = 0 := by linear_combination -hi' / 2
    exact Complex.I_ne_zero this
  · rintro ⟨ξ, hξ, habs⟩
    obtain ⟨n, hn, _⟩ := part3 ℂ ξ hξ
    have h2 := habs (Units.mk0 2 two_ne_zero)
    rw [hn] at h2
    have h2' := congrArg Units.val h2
    simp [OMA.S_mo_226810.absCharC] at h2'
    have hn1 : n = 1 := n_eq_one h2'
    subst hn1
    have hm := habs (Units.mk0 (-1) (by norm_num))
    rw [hn] at hm
    have hm' := congrArg Units.val hm
    simp [OMA.S_mo_226810.absCharC] at hm'
    norm_num at hm'
