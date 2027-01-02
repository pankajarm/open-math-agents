import OMAStatements.S_mo_506620_c2
import Mathlib

open Polynomial OMA.S_mo_506620_c2

namespace P506620

variable {F : Type} [Field F]

/-- coefficient of the pull-back of a monomial -/
lemma blow_monomial (s : Fin 2 →₀ ℕ) (a : F) :
    blow F (MvPolynomial.monomial s a) = C (C a * X ^ (s 1)) * X ^ (s.degree) := by
  rw [blow, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.degree_eq_sum]
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply, mul_pow, pow_add, map_mul, map_pow]
  ring

/-- The `k`-th coefficient sees exactly the degree `k` part. -/
lemma coeff_coeff_blow (f : MvPolynomial (Fin 2) F) (k j : ℕ) :
    ((blow F f).coeff k).coeff j =
      ∑ s ∈ f.support, if s.degree = k ∧ s 1 = j then f.coeff s else 0 := by
  conv_lhs => rw [f.as_sum]
  simp only [map_sum, finset_sum_coeff]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [blow_monomial, coeff_C_mul, coeff_X_pow]
  by_cases h : s.degree = k
  · subst h
    simp [coeff_C_mul, coeff_X_pow, eq_comm]
  · rw [if_neg (fun h' => h h'.symm)]
    simp [h]

lemma coeff_blow_single (f : MvPolynomial (Fin 2) F) (s : Fin 2 →₀ ℕ) :
    ((blow F f).coeff s.degree).coeff (s 1) = f.coeff s := by
  rw [coeff_coeff_blow, Finset.sum_eq_single s]
  · simp
  · intro b _ hb
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hb
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two] at h1
    ext i
    fin_cases i
    · simp only [Fin.zero_eta]; omega
    · exact h2
  · intro h
    simpa using h

lemma ord_blow {f : MvPolynomial (Fin 2) F} {m : ℕ} (h : VanishingOrder f m) :
    ordE (blow F f) = m := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 h2
  rw [MvPolynomial.coeff_homogeneousComponent] at hs
  have hsm : s.degree = m := by
    by_contra hc
    exact hs (if_neg hc)
  rw [if_pos hsm] at hs
  have hm : (blow F f).coeff m ≠ 0 := by
    intro h0
    apply hs
    rw [← coeff_blow_single, hsm, h0, coeff_zero]
  refine le_antisymm (natTrailingDegree_le_of_ne_zero hm) ?_
  refine le_natTrailingDegree (fun h0 => hm (by rw [h0, coeff_zero])) fun i hi => ?_
  ext j
  rw [coeff_coeff_blow, coeff_zero]
  refine Finset.sum_eq_zero fun t _ => ?_
  split_ifs with ht
  · have := congrArg (MvPolynomial.coeff t) (h1 i hi)
    rwa [MvPolynomial.coeff_homogeneousComponent, if_pos ht.1, MvPolynomial.coeff_zero] at this
  · rfl

lemma coeff_zero_blow (u : MvPolynomial (Fin 2) F) :
    (blow F u).coeff 0 = C (MvPolynomial.constantCoeff u) := by
  ext j
  rw [coeff_coeff_blow, coeff_C]
  have key : ∀ s : Fin 2 →₀ ℕ, s.degree = 0 ↔ s = 0 := fun s => Finsupp.degree_eq_zero_iff s
  by_cases hj : j = 0
  · subst hj
    have := coeff_blow_single u 0
    rw [coeff_coeff_blow] at this
    simpa [MvPolynomial.constantCoeff_eq] using this
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun s _ => if_neg ?_
    rintro ⟨h1, h2⟩
    rw [key] at h1
    subst h1
    exact hj (by simpa using h2.symm)

lemma unit_ord {u : MvPolynomial (Fin 2) F} (hu : MvPolynomial.constantCoeff u ≠ 0) :
    ordE (blow F u) = 0 ∧
      leadE (blow F u) = algebraMap F (RatFunc F) (MvPolynomial.constantCoeff u) := by
  have h0 : (blow F u).coeff 0 ≠ 0 := by
    rw [coeff_zero_blow]; exact C_ne_zero.2 hu
  have h1 : (blow F u).natTrailingDegree = 0 :=
    Nat.le_zero.1 (natTrailingDegree_le_of_ne_zero h0)
  refine ⟨h1, ?_⟩
  rw [leadE, trailingCoeff, h1, coeff_zero_blow, IsScalarTower.algebraMap_apply F F[X] (RatFunc F)]
  rfl

lemma tame_unit {f u : MvPolynomial (Fin 2) F} (hu : MvPolynomial.constantCoeff u ≠ 0) :
    tameE (blow F f) (blow F u) =
      algebraMap F (RatFunc F) ((MvPolynomial.constantCoeff u) ^ ordE (blow F f))⁻¹ := by
  obtain ⟨h1, h2⟩ := unit_ord hu
  rw [tameE, h1, h2]
  simp

lemma isSquare_const (c : F) : IsSquare (algebraMap F (RatFunc F) c) ↔ IsSquare c := by
  constructor
  · rintro ⟨r, hr⟩
    have hint : IsIntegral F[X] r := by
      refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
      rw [sq, ← hr, IsScalarTower.algebraMap_apply F F[X] (RatFunc F)]
      exact isIntegral_algebraMap
    obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [IsScalarTower.algebraMap_apply F F[X] (RatFunc F), ← map_mul] at hr
    have hp : algebraMap F F[X] c = p * p := IsFractionRing.injective F[X] (RatFunc F) hr
    refine ⟨p.eval 0, ?_⟩
    have := congrArg (eval 0) hp
    simpa using this
  · rintro ⟨r, rfl⟩
    exact ⟨algebraMap F (RatFunc F) r, map_mul _ _ _⟩

lemma isSquare_pow_inv {c : F} (hc : c ≠ 0) (m : ℕ) :
    ¬ IsSquare ((c ^ m)⁻¹) ↔ Odd m ∧ ¬ IsSquare c := by
  rw [isSquare_inv]
  rcases Nat.even_or_odd m with hm | hm
  · have : IsSquare (c ^ m) := hm.isSquare_pow c
    simp [this, Nat.not_odd_iff_even.2 hm]
  · obtain ⟨k, rfl⟩ := hm
    have : IsSquare (c ^ (2 * k + 1)) ↔ IsSquare c := by
      constructor
      · rintro ⟨r, hr⟩
        refine ⟨r / c ^ k, ?_⟩
        field_simp
        rw [sq r, ← hr]; ring
      · rintro ⟨r, rfl⟩
        exact ⟨r ^ (2 * k + 1), by rw [mul_pow]⟩
    rw [this]
    simp

end P506620

open P506620 in
theorem OMA.solution : type_of% @OMA.S_mo_506620_c2.main := by
  intro F _ f u m n v w hf hu hv hw
  have ho := ord_blow hf
  have hr : residueE f u v w =
      algebraMap F (RatFunc F) ((MvPolynomial.constantCoeff u) ^ m)⁻¹ := by
    rw [residueE, tame_unit hu, ho, Finset.prod_eq_one, mul_one]
    intro i _
    rw [tame_unit (hw i), (unit_ord (hv i)).1]
    simp
  refine ⟨ho, hr, ?_⟩
  rw [hr, isSquare_const, isSquare_pow_inv hu]
