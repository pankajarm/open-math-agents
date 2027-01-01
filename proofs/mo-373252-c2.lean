import OMAStatements.S_mo_373252_c2
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

open OMA.S_mo_373252_c2 Polynomial

variable {K : Type} [Field K]

private lemma no_negative_section {d : ℤ} (hd : d < 0)
    (p q : Polynomial K) (h : matchOnOverlap d p q) : p = 0 ∧ q = 0 := by
  have van (f : Polynomial K) :
      LaurentPolynomial.trunc (LaurentPolynomial.invert f.toLaurent *
        LaurentPolynomial.T d) = 0 := by
    refine f.induction_on' ?_ ?_
    · intro a b ha hb
      rw [map_add, map_add, add_mul, map_add, ha, hb, zero_add]
    · intro n r
      rw [toLaurent_C_mul_T, map_mul LaurentPolynomial.invert, LaurentPolynomial.invert_C,
        LaurentPolynomial.invert_T, LaurentPolynomial.mul_T_assoc,
        LaurentPolynomial.trunc_C_mul_T, if_neg (by omega)]
  unfold matchOnOverlap at h
  have hp : p = 0 := by
    rw [← p.trunc_toLaurent, h, van]
  refine ⟨hp, ?_⟩
  rw [hp, map_zero] at h
  apply Polynomial.toLaurent_injective
  apply LaurentPolynomial.invert.injective
  rw [map_zero, map_zero, ← mul_left_inj_of_invertible (c := LaurentPolynomial.T d), zero_mul]
  exact h.symm

private lemma remove_chart_term (P : Chart K) (h : transverse P = 0) : removable P := by
  obtain ⟨B, hb⟩ := X_dvd_sub_C (p := P)
  obtain ⟨A, ha⟩ := X_dvd_iff.mpr (show (P.coeff 0).coeff 0 = 0 from h)
  have hs : P = X * B + C X * C A := by
    rw [← map_mul, ← ha, ← hb, sub_add_cancel]
  refine ⟨C A, B, hs, ?_⟩
  intro R _ φ t ht
  rw [hs, map_add, map_mul, map_mul, map_mul]
  calc
    _ = φ X * φ (C X) + t * (φ X * φ B + φ (C X) * φ (C A)) +
        t^2 * φ (C A) * φ B := by ring
    _ = _ := by rw [ht, zero_mul, zero_mul, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_373252_c2.main := by
  intro K _ d
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨p, q, h, hp⟩
    by_contra! hd
    exact hp (no_negative_section hd p q h).1
  · intro hd
    refine ⟨X ^ d.toNat, 1, ?_, pow_ne_zero _ X_ne_zero⟩
    unfold matchOnOverlap
    rw [toLaurent_X_pow, map_one, map_one, one_mul, Int.toNat_of_nonneg hd]
  · intro hd P Q h
    obtain ⟨hp, hq⟩ := no_negative_section hd _ _ h
    exact ⟨hp, hq, remove_chart_term P hp, remove_chart_term Q hq⟩
