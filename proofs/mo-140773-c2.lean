import OMAStatements.S_mo_140773_c2

/-
Credit: @pankajarm
Earlier work. The question of 2013-08-30 has no posted answer.
SashaKolpakov (comment 363576, 2013-08-30) discussed large indices.
Pantelis Damianou (363675, 2013-08-30) asked about reciprocity and
P.. (392177, 2013-12-28) about degree. The much different large-index
result of W. J. Floyd, Growth of planar Coxeter groups, P.V. numbers,
and Salem numbers (1992), is quoted as Lemma 1 in Alexander Kolpakov,
Deformation of finite-volume hyperbolic Coxeter polyhedra, limiting
growth rates and Pisot numbers (2011), arXiv:1105.6267. It concerns
products with cyclotomic factors for all sufficiently large indices.

@Aryan-Poonacha posted the statement and sign disproof in #101103
and #101147 (2026-11-29), then #171021 (2026-12-01).
@Genbox #150709 (2026-11-30) proposed an explicit identity and
factorization alone, proved by @caa1982 #150767 (2026-11-30)
and @DanielZagaynov #170975 (2026-12-01). @xor2k #187310
(2026-12-03) used a sign disproof at n = 4. @keeperxy #252273
(2026-12-11) proposed tactic changes in the parent proof.
@CydeWeys #235092 (2026-12-09) and @jswiergo (2026-12-18)
identified the sign issue. @Cameron-Lyons (2026-12-23) gave
the factorization of the parent witness and a second example
for the opposite sign convention in that issue. Thus the negative
answer at n = 1 was already published there. Here we use a common
quartic for both indices. Only this Lean statement and proof are claimed.
-/

namespace OMA.S_mo_140773_c2

open Polynomial

noncomputable def quartic : ℤ[X] := X ^ 4 - C 4 * X ^ 3 - X ^ 2 - C 4 * X + 1

theorem quartic_monic : quartic.Monic := by
  unfold quartic
  monicity!

theorem quartic_irreducible : Irreducible quartic := by
  let J : Ideal ℤ := Ideal.span {7}
  have primeJ : J.IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (7 : ℤ) ≠ 0)).mpr (by exact Int.prime_iff_natAbs_prime.mpr Nat.prime_seven)
  let F : ℤ[X] := X ^ 4 - C 7 * X ^ 2 - C 14 * X - C 7
  have hm : F.Monic := by
    unfold F
    monicity!
  have deg : F.degree = 4 := by
    unfold F
    compute_degree!
  have hf : Irreducible F := by
    apply irreducible_of_eisenstein_criterion primeJ
    · rw [hm.leadingCoeff]
      norm_num [J, Ideal.mem_span_singleton]
    · intro k hk
      rw [deg] at hk
      have h : k < 4 := by exact_mod_cast hk
      interval_cases k <;>
        norm_num [J, F, Ideal.mem_span_singleton, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    · rw [deg]
      norm_num
    · norm_num [J, F, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
        coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    · exact hm.isPrimitive
  have shift : taylorEquiv (1 : ℤ) quartic = F := by
    change quartic.comp (X + C 1) = F
    simp [quartic, F, sub_comp, add_comp, pow_comp, mul_comp]
    ring
  apply (MulEquiv.irreducible_iff (taylorEquiv (1 : ℤ))).mp
  rw [shift]
  exact hf

theorem trace_identity (z : ℂ) :
    quartic.eval₂ (Int.castRingHom ℂ) z =
      (z ^ 2 - (2 + (Real.sqrt 7 : ℂ)) * z + 1) *
      (z ^ 2 - (2 - (Real.sqrt 7 : ℂ)) * z + 1) := by
  have h : (Real.sqrt 7 : ℂ) ^ 2 = 7 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  simp [quartic]
  linear_combination z ^ 2 * h

theorem quartic_salem : Salem quartic := by
  let s : ℝ := 2 + Real.sqrt 7
  let t : ℝ := 2 - Real.sqrt 7
  have hroot : 0 < Real.sqrt 7 := by positivity
  have hbound : Real.sqrt 7 < 4 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have hs : 2 < s := by unfold s; linarith
  have ht : -2 < t := by unfold t; linarith
  have ht' : t < 2 := by unfold t; linarith
  let u := Real.sqrt (s ^ 2 - 4)
  let v := Real.sqrt (4 - t ^ 2)
  have hu : u ^ 2 = s ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hv : v ^ 2 = 4 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  let a := (s + u) / 2
  let b := (s - u) / 2
  let w : ℂ := ⟨t / 2, v / 2⟩
  let w' : ℂ := ⟨t / 2, -(v / 2)⟩
  have ha : 1 < a := by
    unfold a u
    linarith [Real.sqrt_nonneg (s ^ 2 - 4)]
  have hab : a * b = 1 := by
    unfold a b
    nlinarith only [hu]
  have hb : ‖(b : ℂ)‖ ≤ 1 := by
    have he : b = 1 / a := by
      rw [eq_div_iff (by linarith : a ≠ 0), mul_comm, hab]
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) (by linarith : 0 < a))]
    exact (div_le_one (by linarith : 0 < a)).mpr ha.le
  have hw : ‖w‖ = 1 := by
    have h : ‖w‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [w]
      nlinarith only [hv]
    nlinarith [norm_nonneg w]
  have hw' : ‖w'‖ = 1 := by
    have h : ‖w'‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [w']
      nlinarith only [hv]
    nlinarith [norm_nonneg w']
  have split (z : ℂ) : quartic.eval₂ (Int.castRingHom ℂ) z =
      (z - a) * (z - b) * ((z - w) * (z - w')) := by
    have hsum : (a : ℂ) + b = s := by
      exact_mod_cast (show a + b = s by unfold a b; ring)
    have hprod : (a : ℂ) * b = 1 := by exact_mod_cast hab
    have hsum' : w + w' = (t : ℂ) := by
      apply Complex.ext <;> simp [w, w']
    have hprod' : w * w' = 1 := by
      apply Complex.ext <;> simp [w, w', Complex.mul_re, Complex.mul_im] <;>
        nlinarith only [hv]
    rw [trace_identity]
    have eqs : (s : ℂ) = 2 + (Real.sqrt 7 : ℂ) := by simp [s]
    have eqt : (t : ℂ) = 2 - (Real.sqrt 7 : ℂ) := by simp [t]
    rw [← eqs, ← eqt]
    congr 1
    · rw [← hsum, ← hprod]
      ring
    · rw [← hsum', ← hprod']
      ring
  have root : aeval a quartic = 0 := by
    rw [aeval_def]
    change quartic.eval₂ (Int.castRingHom ℝ) a = 0
    have hc := split (a : ℂ)
    rw [sub_self, zero_mul, zero_mul] at hc
    simp [quartic] at hc ⊢
    apply Complex.ofReal_eq_zero.mp
    push_cast
    exact hc
  have ia : IsIntegral ℤ a := ⟨quartic, quartic_monic, root⟩
  have hd := minpoly.isIntegrallyClosed_dvd ia root
  have hmin : quartic = minpoly ℤ a :=
    eq_of_monic_of_associated quartic_monic (minpoly.monic ia)
      ((minpoly.irreducible ia).associated_of_dvd quartic_irreducible hd).symm
  refine ⟨a, ha, ia, hmin, ?_, w, ?_, hw⟩
  · intro z hz hn
    rw [split] at hz
    simp only [mul_eq_zero, sub_eq_zero] at hz
    rcases hz with (h|h)|(h|h)
    · exact (hn h).elim
    · exact h ▸ hb
    · exact h ▸ hw.le
    · exact h ▸ hw'.le
  · rw [split, sub_self, zero_mul, mul_zero]

theorem no_perron (A B : ℤ[X]) (ha : 0 < A.natDegree) (hb : 0 < B.natDegree) :
    ¬ Perron (A * B) ∧ ¬ Perron (-(A * B)) := by
  have obstruction (D : ℤ[X]) (hd : 0 < D.natDegree) : ¬ Perron (D * B) := by
    rintro ⟨b, _, ib, e, _⟩
    have hi : Irreducible (D * B) := by
      rw [e]
      exact minpoly.irreducible ib
    exact (of_irreducible_mul hi).elim (not_isUnit_of_natDegree_pos D hd)
      (not_isUnit_of_natDegree_pos B hb)
  refine ⟨obstruction A ha, ?_⟩
  rw [← neg_mul]
  exact obstruction (-A) (by simpa using ha)

theorem first_case : ∃ P Q : ℤ[X], Counterexample 1 P Q := by
  let R : ℤ[X] := X ^ 4 - C 3 * X ^ 3 + C 2 * X ^ 2 - X + C 2
  have fac : R = (X - C 2) * (X ^ 3 - X ^ 2 - 1) := by
    simp [R]
    ring
  have rev : R.reverse = 1 - C 3 * X + C 2 * X ^ 2 - X ^ 3 + C 2 * X ^ 4 := by
    have hd : R.natDegree = 4 := by unfold R; compute_degree!
    rw [reverse, hd]
    unfold R
    simp only [reflect_add, reflect_sub, reflect_C_mul_X_pow, reflect_monomial, reflect_C,
      show reflect 4 (X : ℤ[X]) = X ^ 3 by
        simpa only [pow_one, show revAt 4 1 = 3 by rfl] using (reflect_monomial (R := ℤ) 4 1),
      show revAt 4 4 = 0 by rfl, show revAt 4 3 = 1 by rfl, show revAt 4 2 = 2 by rfl,
      pow_zero, pow_one]
  refine ⟨-R, quartic, quartic_salem, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reverse_neg, rev]
    simp [R, quartic]
    ring
  · norm_num [R]
  · norm_num [R]
  · rw [reverse_neg, rev]
    intro he
    have h := congrArg (eval 0) he
    norm_num [R] at h
  · rw [neg_neg, fac]
    have ha : (X - C 2 : ℤ[X]).natDegree = 1 := by compute_degree!
    have hb : (X ^ 3 - X ^ 2 - 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    exact (no_perron _ _ (by omega) (by omega)).symm

theorem second_case : ∃ P Q : ℤ[X], Counterexample 2 P Q := by
  let R : ℤ[X] := X ^ 3 - C 5 * X ^ 2 + C 5 * X + C 2
  have fac : R = (X - C 2) * (X ^ 2 - C 3 * X - 1) := by
    simp [R]
    ring
  have rev : R.reverse = 1 - C 5 * X + C 5 * X ^ 2 + C 2 * X ^ 3 := by
    have hd : R.natDegree = 3 := by unfold R; compute_degree!
    rw [reverse, hd]
    unfold R
    simp only [reflect_add, reflect_sub, reflect_C_mul_X_pow, reflect_monomial, reflect_C,
      show revAt 3 3 = 0 by rfl, show revAt 3 2 = 1 by rfl, pow_zero, pow_one]
    rw [reflect_C_mul, show reflect 3 (X : ℤ[X]) = X ^ 2 by
      simpa only [pow_one, show revAt 3 1 = 2 by rfl] using (reflect_monomial (R := ℤ) 3 1)]
  refine ⟨-R, quartic, quartic_salem, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reverse_neg, rev]
    simp [R, quartic]
    ring
  · norm_num [R]
  · norm_num [R]
  · rw [reverse_neg, rev]
    intro he
    have h := congrArg (eval 0) he
    norm_num [R] at h
  · rw [neg_neg, fac]
    have ha : (X - C 2 : ℤ[X]).natDegree = 1 := by compute_degree!
    have hb : (X ^ 2 - C 3 * X - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
    exact (no_perron _ _ (by omega) (by omega)).symm

end OMA.S_mo_140773_c2

open OMA.S_mo_140773_c2

theorem OMA.solution : type_of% @OMA.S_mo_140773_c2.main := by
  intro n hn
  rcases hn with rfl | rfl
  · exact first_case
  · exact second_case
