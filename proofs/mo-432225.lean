import OMAStatements.S_mo_432225

namespace OMA_mo_432225

open scoped BigOperators
open Polynomial OMA.S_mo_432225

-- ============================================================================
-- Helper: Real square root via sSup (no extra imports needed)
-- ============================================================================

private noncomputable def rsqrt (a : ℝ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ t * t ≤ a}

private lemma rsqrt_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ rsqrt a := by
  have hmem : (0 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ t * t ≤ a} := ⟨le_refl 0, by simpa using ha⟩
  have hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ t * t ≤ a} := by
    refine ⟨a + 1, fun t ht => ?_⟩
    by_contra hlt
    push Not at hlt
    have h1 : a + 1 < t * t := by nlinarith [ht.1]
    linarith [ht.2]
  exact le_csSup hbdd hmem

private lemma rsqrt_mul_self {a : ℝ} (ha : 0 ≤ a) : rsqrt a * rsqrt a = a := by
  set S := {t : ℝ | 0 ≤ t ∧ t * t ≤ a}
  have hne : S.Nonempty := ⟨0, le_refl 0, by simpa using ha⟩
  have hbdd : BddAbove S := by
    refine ⟨a + 1, fun t ht => ?_⟩
    by_contra hlt; push Not at hlt
    have : a + 1 < t * t := by nlinarith [ht.1]
    linarith [ht.2]
  set s := sSup S
  have hs0 : 0 ≤ s := le_csSup hbdd ⟨le_refl 0, by simpa using ha⟩
  rcases lt_trichotomy (s * s) a with hlt | heq | hgt
  · exfalso
    set eps := min 1 ((a - s * s) / (2 * s + 2))
    have heps_pos : 0 < eps := by
      apply lt_min (by norm_num)
      exact div_pos (by linarith) (by linarith)
    have heps1 : eps ≤ 1 := min_le_left _ _
    have heps2 : eps ≤ (a - s * s) / (2 * s + 2) := min_le_right _ _
    have hmul : eps * (2 * s + 2) ≤ a - s * s := (le_div_iff₀ (by linarith)).mp heps2
    have hmem : s + eps ∈ S := by
      refine ⟨by linarith, ?_⟩
      nlinarith
    have hle : s + eps ≤ s := le_csSup hbdd hmem
    linarith
  · exact heq
  · exfalso
    have hs_pos : 0 < s := by
      by_contra h; push Not at h
      have hs0' : s = 0 := le_antisymm h hs0
      rw [hs0', mul_zero] at hgt
      linarith
    set eps := min s ((s * s - a) / (2 * s))
    have heps_pos : 0 < eps := by
      apply lt_min hs_pos
      exact div_pos (by linarith) (by linarith)
    have hbound : ∀ t ∈ S, t ≤ s - eps := by
      intro t ht
      by_contra hlt; push Not at hlt
      have heps1 : eps ≤ s := min_le_left _ _
      have heps2 : eps ≤ (s * s - a) / (2 * s) := min_le_right _ _
      have hmul : eps * (2 * s) ≤ s * s - a := (le_div_iff₀ (by linarith)).mp heps2
      have hsq : (s - eps) * (s - eps) ≤ t * t := by nlinarith [ht.1]
      nlinarith [ht.2]
    have hle : s ≤ s - eps := csSup_le hne hbound
    linarith

private lemma rsqrt_pos {a : ℝ} (ha : 0 < a) : 0 < rsqrt a := by
  have h0 : 0 ≤ rsqrt a := rsqrt_nonneg (le_of_lt ha)
  rcases eq_or_lt_of_le h0 with heq | hlt
  · exfalso
    have h := rsqrt_mul_self (le_of_lt ha)
    rw [← heq, zero_mul] at h
    linarith
  · exact hlt

-- ============================================================================
-- Part 1: Hopf map, projective uniqueness, antipodal linear independence
-- ============================================================================

private lemma hopfMap_normSq_add (u v : ℂ) :
    (hopfMap u v 0) ^ 2 + (hopfMap u v 1) ^ 2 + (hopfMap u v 2) ^ 2 =
      (Complex.normSq u + Complex.normSq v) ^ 2 := by
  simp only [hopfMap, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma hopfMap_eq_zero_iff (u v : ℂ) : hopfMap u v = 0 ↔ (u, v) = (0, 0) := by
  constructor
  · intro h
    have h0 := hopfMap_normSq_add u v
    rw [h] at h0
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at h0
    have hsum : Complex.normSq u + Complex.normSq v = 0 := by nlinarith
    have hu0 : Complex.normSq u = 0 := by
      linarith [Complex.normSq_nonneg u, Complex.normSq_nonneg v]
    have hv0 : Complex.normSq v = 0 := by linarith [Complex.normSq_nonneg u]
    exact Prod.ext (Complex.normSq_eq_zero.mp hu0) (Complex.normSq_eq_zero.mp hv0)
  · intro h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    funext i; fin_cases i <;> simp [hopfMap]

private lemma hopfFactor_ne_zero {u v : ℂ} (h : (u, v) ≠ (0, 0)) : hopfFactor u v ≠ 0 := by
  intro h0
  apply h
  have hcuX : C u * X = monomial 1 u := by
    rw [← monomial_zero_left, X, monomial_mul_monomial, zero_add, mul_one]
  have hc1 := congrArg (fun p : Polynomial ℂ => p.coeff 1) h0
  have hc0 := congrArg (fun p : Polynomial ℂ => p.coeff 0) h0
  simp [hopfFactor, hcuX] at hc1 hc0
  exact Prod.ext hc1 hc0

private lemma hopfFactor_natDegree_le (u v : ℂ) : (hopfFactor u v).natDegree ≤ 1 := by
  unfold hopfFactor
  calc (C u * X - C v).natDegree
      ≤ max (C u * X).natDegree (C v).natDegree := natDegree_sub_le _ _
    _ ≤ max ((C u).natDegree + X.natDegree) 0 := by
        gcongr
        · exact natDegree_mul_le
        · simp
    _ ≤ 1 := by simp

private lemma polyProjEq_refl (P : Polynomial ℂ) : PolyProjEq P P :=
  ⟨1, one_ne_zero, by simp⟩

private lemma polyProjEq_symm {P Q : Polynomial ℂ} (h : PolyProjEq P Q) : PolyProjEq Q P := by
  rcases h with ⟨c, hc, rfl⟩
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]

private lemma polyProjEq_trans {P Q R : Polynomial ℂ} (h1 : PolyProjEq P Q) (h2 : PolyProjEq Q R) :
    PolyProjEq P R := by
  rcases h1 with ⟨c1, hc1, rfl⟩
  rcases h2 with ⟨c2, hc2, rfl⟩
  refine ⟨c2 * c1, mul_ne_zero hc2 hc1, ?_⟩
  rw [map_mul, mul_assoc]

private lemma polyProjEq_mul {P₁ Q₁ P₂ Q₂ : Polynomial ℂ}
    (h1 : PolyProjEq P₁ Q₁) (h2 : PolyProjEq P₂ Q₂) : PolyProjEq (P₁ * P₂) (Q₁ * Q₂) := by
  rcases h1 with ⟨c1, hc1, rfl⟩
  rcases h2 with ⟨c2, hc2, rfl⟩
  refine ⟨c1 * c2, mul_ne_zero hc1 hc2, ?_⟩
  rw [map_mul]; ring

private lemma polyProjEq_pow {P Q : Polynomial ℂ} (h : PolyProjEq P Q) (n : ℕ) :
    PolyProjEq (P ^ n) (Q ^ n) := by
  rcases h with ⟨c, hc, rfl⟩
  refine ⟨c ^ n, pow_ne_zero n hc, ?_⟩
  rw [mul_pow, map_pow]

private lemma polyProjEq_prod {ι : Type*} (s : Finset ι) (f g : ι → Polynomial ℂ)
    (h : ∀ i ∈ s, PolyProjEq (f i) (g i)) :
    PolyProjEq (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyProjEq_refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact polyProjEq_mul (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma coeff_add_poly (P Q : Polynomial ℂ) (k : ℕ) :
    (P + Q).coeff k = P.coeff k + Q.coeff k := rfl

lemma part1 (w : Fin 3 → ℝ) (hw : w ≠ 0) :
    (∃ u v : ℂ, (u, v) ≠ (0, 0) ∧ hopfMap u v = w) ∧
    (∀ u₁ v₁ u₂ v₂ : ℂ,
      (u₁, v₁) ≠ (0, 0) → (u₂, v₂) ≠ (0, 0) →
      hopfMap u₁ v₁ = w → hopfMap u₂ v₂ = w →
      PolyProjEq (hopfFactor u₁ v₁) (hopfFactor u₂ v₂)) ∧
    (∀ u v : ℂ, (u, v) ≠ (0, 0) → hopfMap u v = w →
      hopfMap (-star v) (star u) = -w ∧
      ∀ c₁ c₂ : ℂ,
        C c₁ * hopfFactor u v + C c₂ * hopfFactor (-star v) (star u) = 0 →
        c₁ = 0 ∧ c₂ = 0) := by
  have hw_sq_pos : 0 < w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    have h2 : w 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    apply hw; funext i; fin_cases i <;> assumption
  refine ⟨?_, ?_, ?_⟩
  · -- (1a) Existence of Hopf lift
    set R := rsqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)
    have hR_pos : 0 < R := rsqrt_pos hw_sq_pos
    have hR_sq : R * R = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := rsqrt_mul_self (le_of_lt hw_sq_pos)
    by_cases hw2 : 0 ≤ w 2
    · have hRp_pos : 0 < (R + w 2) / 2 := by linarith
      set r := rsqrt ((R + w 2) / 2)
      have hr_pos : 0 < r := rsqrt_pos hRp_pos
      have hr_sq : r * r = (R + w 2) / 2 := rsqrt_mul_self (le_of_lt hRp_pos)
      let u : ℂ := (r : ℂ)
      let v : ℂ := ((w 0 / (2 * r) : ℝ) : ℂ) + Complex.I * ((-w 1 / (2 * r) : ℝ) : ℂ)
      refine ⟨u, v, ?_, ?_⟩
      · intro h
        have hu : u = 0 := (Prod.mk.inj h).1
        have hr0 : r = 0 := Complex.ofReal_eq_zero.mp hu
        linarith
      · funext i; fin_cases i
        · simp only [hopfMap, u, v, Complex.star_def, map_add, map_mul, Complex.conj_I,
            Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.add_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
          field_simp [ne_of_gt hr_pos]
          change _ = w 0; ring
        · simp only [hopfMap, u, v, Complex.star_def, map_add, map_mul, Complex.conj_I,
            Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.add_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
          field_simp [ne_of_gt hr_pos]
          change _ = w 1; ring
        · simp only [hopfMap, u, v, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im,
            Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
            Complex.I_im]
          have hr_ne : r ≠ 0 := ne_of_gt hr_pos
          have hR2 : w 0 ^ 2 + w 1 ^ 2 = (R - w 2) * (R + w 2) := by nlinarith
          have hcalc : r * r - (w 0 / (2 * r)) * (w 0 / (2 * r)) -
              (-w 1 / (2 * r)) * (-w 1 / (2 * r)) = w 2 := by
            field_simp [hr_ne]
            have h4 : 4 * (r * r) * (r * r) = (R + w 2) * (R + w 2) := by rw [hr_sq]; ring
            nlinarith
          change _ = w 2; linarith
    · have hw2 : w 2 < 0 := lt_of_not_ge hw2
      have hRm_pos : 0 < (R - w 2) / 2 := by linarith
      set r := rsqrt ((R - w 2) / 2)
      have hr_pos : 0 < r := rsqrt_pos hRm_pos
      have hr_sq : r * r = (R - w 2) / 2 := rsqrt_mul_self (le_of_lt hRm_pos)
      let u : ℂ := ((w 0 / (2 * r) : ℝ) : ℂ) + Complex.I * ((w 1 / (2 * r) : ℝ) : ℂ)
      let v : ℂ := (r : ℂ)
      refine ⟨u, v, ?_, ?_⟩
      · intro h
        have hv : v = 0 := (Prod.mk.inj h).2
        have hr0 : r = 0 := Complex.ofReal_eq_zero.mp hv
        linarith
      · funext i; fin_cases i
        · simp only [hopfMap, u, v, Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.I_re, Complex.I_im]
          field_simp [ne_of_gt hr_pos]
          change _ = w 0; ring
        · simp only [hopfMap, u, v, Complex.star_def, Complex.conj_ofReal, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.I_re, Complex.I_im]
          field_simp [ne_of_gt hr_pos]
          change _ + (_ + (_ + w 1)) = w 1; ring
        · simp only [hopfMap, u, v, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im,
            Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
            Complex.I_im]
          have hr_ne : r ≠ 0 := ne_of_gt hr_pos
          have hR2 : w 0 ^ 2 + w 1 ^ 2 = (R - w 2) * (R + w 2) := by nlinarith
          have hcalc : (w 0 / (2 * r)) * (w 0 / (2 * r)) +
              (w 1 / (2 * r)) * (w 1 / (2 * r)) - r * r = w 2 := by
            field_simp [hr_ne]
            have h4 : 4 * (r * r) * (r * r) = (R - w 2) * (R - w 2) := by rw [hr_sq]; ring
            nlinarith
          change _ = w 2; linarith
  · -- (1b) Projective uniqueness
    intro u₁ v₁ u₂ v₂ h1 h2 hm1 hm2
    have hsum_sq : (Complex.normSq u₁ + Complex.normSq v₁) ^ 2 =
        (Complex.normSq u₂ + Complex.normSq v₂) ^ 2 := by
      rw [← hopfMap_normSq_add u₁ v₁, ← hopfMap_normSq_add u₂ v₂, hm1, hm2]
    have hsum : Complex.normSq u₁ + Complex.normSq v₁ =
        Complex.normSq u₂ + Complex.normSq v₂ := by
      nlinarith [Complex.normSq_nonneg u₁, Complex.normSq_nonneg v₁,
        Complex.normSq_nonneg u₂, Complex.normSq_nonneg v₂]
    have hdiff : Complex.normSq u₁ - Complex.normSq v₁ =
        Complex.normSq u₂ - Complex.normSq v₂ := by
      have := congrFun (hm1.trans hm2.symm) 2
      simpa [hopfMap] using this
    have hu_sq : Complex.normSq u₁ = Complex.normSq u₂ := by linarith
    have hv_sq : Complex.normSq v₁ = Complex.normSq v₂ := by linarith
    have huv : u₁ * star v₁ = u₂ * star v₂ := by
      have hre := congrFun (hm1.trans hm2.symm) 0
      have him := congrFun (hm1.trans hm2.symm) 1
      simp only [hopfMap] at hre him
      apply Complex.ext <;> linarith
    by_cases hu1 : u₁ = 0
    · have hu2 : u₂ = 0 := by
        rw [hu1, Complex.normSq_zero] at hu_sq
        exact Complex.normSq_eq_zero.mp hu_sq.symm
      have hv1 : v₁ ≠ 0 := fun hv => h1 (Prod.ext hu1 hv)
      have hv2 : v₂ ≠ 0 := fun hv => h2 (Prod.ext hu2 hv)
      refine ⟨v₂ / v₁, div_ne_zero hv2 hv1, ?_⟩
      simp only [hopfFactor, hu1, hu2, map_zero, zero_mul, zero_sub]
      rw [mul_neg, ← map_mul, div_mul_cancel₀ _ hv1]
    · have hu2 : u₂ ≠ 0 := fun h => by
        rw [h, Complex.normSq_zero] at hu_sq
        exact hu1 (Complex.normSq_eq_zero.mp hu_sq)
      let c : ℂ := u₂ / u₁
      have hc : c ≠ 0 := div_ne_zero hu2 hu1
      have hc_u : u₂ = c * u₁ := (div_mul_cancel₀ u₂ hu1).symm
      have hc_norm : Complex.normSq c = 1 := by
        simp only [c, Complex.normSq_div, hu_sq]
        exact div_self (fun h => hu2 (Complex.normSq_eq_zero.mp h))
      have hc_mul_star : c * star c = 1 := by
        rw [Complex.star_def, Complex.mul_conj, hc_norm, Complex.ofReal_one]
      have hstar_v : star v₁ = c * star v₂ := by
        apply mul_left_cancel₀ hu1
        rw [huv, hc_u]; ring
      have hc_v : v₂ = c * v₁ := by
        have h1' : star v₂ = star c * star v₁ := by
          rw [hstar_v, ← mul_assoc, mul_comm (star c) c, hc_mul_star, one_mul]
        have h2' := congrArg star h1'
        simpa [star_mul, mul_comm] using h2'
      refine ⟨c, hc, ?_⟩
      simp only [hopfFactor, hc_u, hc_v, map_mul]
      ring
  · -- (1c) Antipodal lift & linear independence
    intro u v huv hm
    constructor
    · rw [← hm]
      funext i; fin_cases i
      · simp [hopfMap, Complex.star_def, mul_comm]; ring
      · simp [hopfMap, Complex.star_def, mul_comm]; ring
      · simp [hopfMap, Complex.normSq_conj]
    · intro c₁ c₂ hlin
      have hlin' : monomial 1 (c₁ * u + c₂ * -star v) + monomial 0 (c₁ * -v + c₂ * -star u) = 0 := by
        have h1' : C c₁ * hopfFactor u v + C c₂ * hopfFactor (-star v) (star u) =
            monomial 1 (c₁ * u + c₂ * -star v) + monomial 0 (c₁ * -v + c₂ * -star u) := by
          have hC : ∀ a : ℂ, C a = monomial 0 a := fun a => (@monomial_zero_left ℂ _ a).symm
          simp only [hopfFactor, hC, X, mul_sub, monomial_mul_monomial, zero_add, mul_one]
          rw [map_add, map_add]
          have hneg1 : c₂ * -star v = -(c₂ * star v) := by ring
          have hneg2 : c₁ * -v = -(c₁ * v) := by ring
          have hneg3 : c₂ * -star u = -(c₂ * star u) := by ring
          rw [hneg1, hneg2, hneg3, map_neg, map_neg, map_neg]
          ring
        rw [← h1', hlin]
      have hX : c₁ * u + c₂ * -star v = 0 := by
        have h := congrArg (fun p : Polynomial ℂ => p.coeff 1) hlin'
        rw [coeff_add_poly, coeff_monomial, coeff_monomial, coeff_zero] at h
        simpa using h
      have h1 : c₁ * -v + c₂ * -star u = 0 := by
        have h := congrArg (fun p : Polynomial ℂ => p.coeff 0) hlin'
        rw [coeff_add_poly, coeff_monomial, coeff_monomial, coeff_zero] at h
        simpa using h
      have hpos : (Complex.normSq u + Complex.normSq v : ℂ) ≠ 0 := by
        intro h0
        have hr : Complex.normSq u + Complex.normSq v = 0 := by
          exact_mod_cast h0
        have hu0 : u = 0 := Complex.normSq_eq_zero.mp
          (by linarith [Complex.normSq_nonneg u, Complex.normSq_nonneg v])
        have hv0 : v = 0 := Complex.normSq_eq_zero.mp
          (by linarith [Complex.normSq_nonneg u, Complex.normSq_nonneg v])
        exact huv (Prod.ext hu0 hv0)
      have hc1_eq : c₁ * (Complex.normSq u + Complex.normSq v : ℂ) = 0 := by
        have hadd : (c₁ * u + c₂ * -star v) * star u + (c₁ * -v + c₂ * -star u) * -star v = 0 := by
          rw [hX, h1]; ring
        have hident : (c₁ * u + c₂ * -star v) * star u + (c₁ * -v + c₂ * -star u) * -star v =
            c₁ * (u * star u + v * star v) := by ring
        rw [hident, Complex.star_def, Complex.mul_conj, Complex.mul_conj] at hadd
        exact_mod_cast hadd
      have hc1 : c₁ = 0 := (mul_eq_zero.mp hc1_eq).resolve_right hpos
      have hc2_eq : c₂ * (Complex.normSq u + Complex.normSq v : ℂ) = 0 := by
        have hadd : (c₁ * u + c₂ * -star v) * (-v) + (c₁ * -v + c₂ * -star u) * (-u) = 0 := by
          rw [hX, h1]; ring
        have hident : (c₁ * u + c₂ * -star v) * (-v) + (c₁ * -v + c₂ * -star u) * (-u) =
            c₂ * (u * star u + v * star v) := by ring
        rw [hident, Complex.star_def, Complex.mul_conj, Complex.mul_conj] at hadd
        exact_mod_cast hadd
      have hc2 : c₂ = 0 := (mul_eq_zero.mp hc2_eq).resolve_right hpos
      exact ⟨hc1, hc2⟩

-- ============================================================================
-- Part 2: Root systems, Weyl group, SU(2) equivariance
-- ============================================================================

private lemma dot_comm {r : ℕ} (u v : Fin r → ℝ) : dot u v = dot v u := by
  simp only [dot, mul_comm]

private lemma dot_add_right {r : ℕ} (u v w : Fin r → ℝ) :
    dot u (fun i => v i + w i) = dot u v + dot u w := by
  simp only [dot, mul_add, Finset.sum_add_distrib]

private lemma dot_sub_right {r : ℕ} (u v w : Fin r → ℝ) :
    dot u (fun i => v i - w i) = dot u v - dot u w := by
  simp only [dot, mul_sub, Finset.sum_sub_distrib]

private lemma dot_smul_right {r : ℕ} (c : ℝ) (u v : Fin r → ℝ) :
    dot u (fun i => c * v i) = c * dot u v := by
  simp only [dot, Finset.mul_sum]
  congr 1; funext i; ring

private lemma dot_self_pos {r : ℕ} {α : Fin r → ℝ} (hα : α ≠ 0) : 0 < dot α α := by
  have hnn : ∀ i : Fin r, 0 ≤ α i * α i := fun i => mul_self_nonneg (α i)
  have hex : ∃ i : Fin r, α i ≠ 0 := by
    by_contra h; exact hα (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
  rcases hex with ⟨i₀, hi₀⟩
  exact Finset.sum_pos' (fun i _ => hnn i) ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

private lemma rootRefl_dot {r : ℕ} {α : Fin r → ℝ} (hα : α ≠ 0) (u v : Fin r → ℝ) :
    dot (rootRefl α u) (rootRefl α v) = dot u v := by
  have hda : dot α α ≠ 0 := ne_of_gt (dot_self_pos hα)
  unfold rootRefl
  rw [dot_sub_right, dot_smul_right, dot_comm _ v, dot_sub_right, dot_smul_right,
    dot_comm (fun i => u i - 2 * dot α u / dot α α * α i) α,
    dot_sub_right, dot_smul_right, dot_comm v u, dot_comm v α, dot_comm α u]
  field_simp [hda]
  ring

private lemma rootRefl_invol {r : ℕ} {α : Fin r → ℝ} (hα : α ≠ 0) (v : Fin r → ℝ) :
    rootRefl α (rootRefl α v) = v := by
  have hda : dot α α ≠ 0 := ne_of_gt (dot_self_pos hα)
  funext i
  unfold rootRefl
  rw [dot_sub_right, dot_smul_right]
  field_simp [hda]
  ring

private lemma weylAct_append {r : ℕ} {R : RootSys r} (w1 w2 : WeylWord R) (v : Fin r → ℝ) :
    weylAct (w1 ++ w2) v = weylAct w1 (weylAct w2 v) := by
  induction w1 with
  | nil => rfl
  | cons a w1 ih => simp [weylAct, ih]

private lemma weylAct_dot {r : ℕ} {R : RootSys r} (w : WeylWord R) (u v : Fin r → ℝ) :
    dot (weylAct w u) (weylAct w v) = dot u v := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [weylAct]
    rw [rootRefl_dot (R.nonzero a.1 a.2), ih]

private lemma weylAct_inv_left {r : ℕ} {R : RootSys r} (w : WeylWord R) (v : Fin r → ℝ) :
    weylAct (weylInv w) (weylAct w v) = v := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [weylInv, List.reverse_cons, weylAct_append, weylAct]
    rw [rootRefl_invol (R.nonzero a.1 a.2)]
    exact ih

private lemma weylAct_inv_right {r : ℕ} {R : RootSys r} (w : WeylWord R) (v : Fin r → ℝ) :
    weylAct w (weylAct (weylInv w) v) = v := by
  have h := weylAct_inv_left (weylInv w) v
  simpa [weylInv, List.reverse_reverse] using h

private lemma weylAct_mem_roots {r : ℕ} {R : RootSys r} (w : WeylWord R) {α : Fin r → ℝ}
    (hα : α ∈ R.roots) : weylAct w α ∈ R.roots := by
  induction w with
  | nil => exact hα
  | cons a w ih => exact R.refl_mem a.1 a.2 _ ih

private lemma posWeightExp_weylAct {r : ℕ} {R : RootSys r} (w : WeylWord R)
    (α lam : Fin r → ℝ) :
    posWeightExp (weylAct w α) (weylAct w lam) = posWeightExp α lam := by
  simp only [posWeightExp, weylAct_dot]

private lemma evalRoot_weylActTriple {r : ℕ} {R : RootSys r} (w : WeylWord R)
    (α : Fin r → ℝ) (x : CartanTriple r) :
    evalRoot α (weylActTriple w x) = evalRoot (weylAct (weylInv w) α) x := by
  funext j
  simp only [evalRoot, weylActTriple]
  rw [← weylAct_dot (weylInv w) α (weylAct w (x j)), weylAct_inv_left]

-- SU(2) lemmas

private lemma ofReal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : ℂ) = ∑ i ∈ s, (f i : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.ofReal_add, ih]

private lemma re_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

private lemma im_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_im, ih]

private lemma su2Ad_linear {r : ℕ} (g : SU2) (α : Fin r → ℝ) (x : CartanTriple r) :
    evalRoot α (su2ActTriple g x) = su2Ad g (evalRoot α x) := by
  have hlin_z : (∑ i : Fin r, (α i : ℂ) * ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ))) =
      ((dot α (x 0) : ℝ) : ℂ) + Complex.I * ((dot α (x 1) : ℝ) : ℂ) := by
    simp only [dot, ofReal_finset_sum, Complex.ofReal_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    congr 1; funext i; ring
  have hlin_zstar : (∑ i : Fin r, (α i : ℂ) * star ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ))) =
      star (((dot α (x 0) : ℝ) : ℂ) + Complex.I * ((dot α (x 1) : ℝ) : ℂ)) := by
    rw [← hlin_z, Complex.star_def, map_sum]
    congr 1; funext i
    simp
  have hlin_w2 : (∑ i : Fin r, (α i : ℂ) * (x 2 i : ℂ)) = ((dot α (x 2) : ℝ) : ℂ) := by
    simp only [dot, ofReal_finset_sum, Complex.ofReal_mul]
  funext j; fin_cases j
  · simp only [evalRoot, su2Ad]
    have hre : (∑ i : Fin r, α i *
        (g.a ^ 2 * ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ)) -
          g.b ^ 2 * star ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ)) -
          2 * g.a * g.b * (x 2 i : ℂ)).re) =
        (∑ i : Fin r, (α i : ℂ) *
          (g.a ^ 2 * ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ)) -
            g.b ^ 2 * star ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ)) -
            2 * g.a * g.b * (x 2 i : ℂ))).re := by
      rw [re_finset_sum]
      congr 1; funext i
      simp [Complex.mul_re]
    change (∑ i : Fin r, α i *
        (g.a ^ 2 * ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ)) -
          g.b ^ 2 * star ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ)) -
          2 * g.a * g.b * (x 2 i : ℂ)).re) = _
    rw [hre]
    congr 1
    have hsplit : (∑ i : Fin r, (α i : ℂ) *
        (g.a ^ 2 * ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ)) -
          g.b ^ 2 * star ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ)) -
          2 * g.a * g.b * (x 2 i : ℂ))) =
        g.a ^ 2 * (∑ i : Fin r, (α i : ℂ) * ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ))) -
        g.b ^ 2 * (∑ i : Fin r, (α i : ℂ) * star ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ))) -
        2 * g.a * g.b * (∑ i : Fin r, (α i : ℂ) * (x 2 i : ℂ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1; funext i; ring
    rw [hsplit, hlin_z, hlin_zstar, hlin_w2]
  · simp only [evalRoot, su2Ad]
    have him : (∑ i : Fin r, α i *
        (g.a ^ 2 * ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ)) -
          g.b ^ 2 * star ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ)) -
          2 * g.a * g.b * (x 2 i : ℂ)).im) =
        (∑ i : Fin r, (α i : ℂ) *
          (g.a ^ 2 * ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ)) -
            g.b ^ 2 * star ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ)) -
            2 * g.a * g.b * (x 2 i : ℂ))).im := by
      rw [im_finset_sum]
      congr 1; funext i
      simp [Complex.mul_im]
    change (∑ i : Fin r, α i *
        (g.a ^ 2 * ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ)) -
          g.b ^ 2 * star ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ)) -
          2 * g.a * g.b * (x 2 i : ℂ)).im) = _
    rw [him]
    congr 1
    have hsplit : (∑ i : Fin r, (α i : ℂ) *
        (g.a ^ 2 * ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ)) -
          g.b ^ 2 * star ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ)) -
          2 * g.a * g.b * (x 2 i : ℂ))) =
        g.a ^ 2 * (∑ i : Fin r, (α i : ℂ) * ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ))) -
        g.b ^ 2 * (∑ i : Fin r, (α i : ℂ) * star ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ))) -
        2 * g.a * g.b * (∑ i : Fin r, (α i : ℂ) * (x 2 i : ℂ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1; funext i; ring
    rw [hsplit, hlin_z, hlin_zstar, hlin_w2]
  · simp only [evalRoot, su2Ad]
    have hre : (∑ i : Fin r, α i * (2 * (g.a * star g.b *
        ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ))).re)) =
        2 * (g.a * star g.b * (∑ i : Fin r, (α i : ℂ) *
          ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ)))).re := by
      rw [Finset.mul_sum, re_finset_sum, Finset.mul_sum]
      congr 1; funext i
      have : (g.a * star g.b * ((α i : ℂ) * ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ)))).re =
          α i * (g.a * star g.b * ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ))).re := by
        have heq : g.a * star g.b * ((α i : ℂ) * ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ))) =
            (α i : ℂ) * (g.a * star g.b * ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ))) := by ring
        rw [heq]; simp [Complex.mul_re]
      rw [this]; ring
    change (∑ i : Fin r, α i *
        ((Complex.normSq g.a - Complex.normSq g.b) * x 2 i +
          2 * (g.a * star g.b * ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ))).re)) = _
    have hadd : (∑ i : Fin r, α i *
        ((Complex.normSq g.a - Complex.normSq g.b) * x 2 i +
          2 * (g.a * star g.b * ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ))).re)) =
        (∑ i : Fin r, α i * ((Complex.normSq g.a - Complex.normSq g.b) * x 2 i)) +
        (∑ i : Fin r, α i * (2 * (g.a * star g.b *
          ((x 0 i : ℂ) + Complex.I * (x 1 i : ℂ))).re)) := by
      rw [← Finset.sum_add_distrib]; congr 1; funext i; ring
    rw [hadd, hre, hlin_z]
    congr 1
    simp only [dot, Finset.mul_sum]
    congr 1; funext i; ring

private lemma hopfMap_su2_equiv (g : SU2) (u v : ℂ) :
    hopfMap (g.a * u + g.b * v) (-star g.b * u + star g.a * v) =
      su2Ad g (hopfMap u v) := by
  funext i; fin_cases i <;>
    simp only [su2Ad, hopfMap, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      pow_two] <;>
    ring

private lemma su2_pair_ne_zero (g : SU2) {u v : ℂ} (h : (u, v) ≠ (0, 0)) :
    (g.a * u + g.b * v, -star g.b * u + star g.a * v) ≠ (0, 0) := by
  intro h0
  rcases Prod.mk.inj h0 with ⟨h1, h2⟩
  have hdet : g.a * star g.a + g.b * star g.b = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj,
      ← Complex.ofReal_add, g.det_one, Complex.ofReal_one]
  have hu : u = 0 := by
    have : (g.a * u + g.b * v) * star g.a - (-star g.b * u + star g.a * v) * g.b = 0 := by
      rw [h1, h2]; ring
    have hcalc : (g.a * u + g.b * v) * star g.a - (-star g.b * u + star g.a * v) * g.b =
        (g.a * star g.a + g.b * star g.b) * u := by ring
    rw [hcalc, hdet, one_mul] at this
    exact this
  have hv : v = 0 := by
    have : (g.a * u + g.b * v) * star g.b + (-star g.b * u + star g.a * v) * g.a = 0 := by
      rw [h1, h2]; ring
    have hcalc : (g.a * u + g.b * v) * star g.b + (-star g.b * u + star g.a * v) * g.a =
        (g.a * star g.a + g.b * star g.b) * v := by ring
    rw [hcalc, hdet, one_mul] at this
    exact this
  exact h (Prod.ext hu hv)

private lemma su2PolyAct_one (g : SU2) (u v : ℂ) :
    su2PolyAct g 1 (hopfFactor u v) =
      hopfFactor (g.a * u + g.b * v) (-star g.b * u + star g.a * v) := by
  have hcuX : C u * X = monomial 1 u := by
    rw [← monomial_zero_left, X, monomial_mul_monomial, zero_add, mul_one]
  have hc0 : (hopfFactor u v).coeff 0 = -v := by
    simp [hopfFactor, hcuX]
  have hc1 : (hopfFactor u v).coeff 1 = u := by
    simp [hopfFactor, hcuX]
  unfold su2PolyAct
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc0, hc1]
  simp only [pow_zero, pow_one, mul_one, map_neg, map_add, map_mul, hopfFactor]
  ring

private lemma su2PolyAct_zero (g : SU2) (d : ℕ) : su2PolyAct g d 0 = 0 := by
  simp [su2PolyAct]

private lemma su2PolyAct_add (g : SU2) (d : ℕ) (P Q : Polynomial ℂ) :
    su2PolyAct g d (P + Q) = su2PolyAct g d P + su2PolyAct g d Q := by
  unfold su2PolyAct
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [coeff_add_poly, map_add]
  ring

private lemma su2PolyAct_sum {ι : Type*} (g : SU2) (d : ℕ) (s : Finset ι)
    (f : ι → Polynomial ℂ) :
    su2PolyAct g d (∑ i ∈ s, f i) = ∑ i ∈ s, su2PolyAct g d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [su2PolyAct_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, su2PolyAct_add, ih]

private lemma su2PolyAct_monomial (g : SU2) {d i : ℕ} (hi : i ≤ d) (c : ℂ) :
    su2PolyAct g d (monomial i c) =
      C c * (C g.a * X + C (star g.b)) ^ i * (C (-g.b) * X + C (star g.a)) ^ (d - i) := by
  unfold su2PolyAct
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hbi; simp [coeff_monomial, hbi.symm]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) h

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add_poly, ih]

private lemma natDegree_finset_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, (f i).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans natDegree_mul_le (Nat.add_le_add_left ih _)

private lemma poly_eq_sum_monomial {d : ℕ} {P : Polynomial ℂ} (hP : P.natDegree ≤ d) :
    P = ∑ i ∈ Finset.range (d + 1), monomial i (P.coeff i) := by
  ext k
  rw [coeff_finset_sum]
  by_cases hk : k ≤ d
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [coeff_monomial, hbk]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
  · have hck : P.coeff k = 0 := by
      by_contra hne
      have hmem : k ∈ P.support := mem_support_iff.mpr hne
      have hle : (k : WithBot ℕ) ≤ P.degree := Finset.le_max hmem
      have hne_bot : P.degree ≠ ⊥ := by
        intro hb; rw [hb] at hle; exact not_le_of_gt (WithBot.bot_lt_coe k) hle
      rcases WithBot.ne_bot_iff_exists.mp hne_bot with ⟨m, hm⟩
      have hnd : P.natDegree = m := by unfold Polynomial.natDegree; rw [← hm]; rfl
      rw [← hm] at hle
      have hkm : k ≤ m := WithBot.coe_le_coe.mp hle
      omega
    rw [hck]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    have hbd : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hbk : b ≠ k := by omega
    simp [coeff_monomial, hbk]

private lemma su2PolyAct_mul (g : SU2) {d₁ d₂ : ℕ} {P Q : Polynomial ℂ}
    (hP : P.natDegree ≤ d₁) (hQ : Q.natDegree ≤ d₂) :
    su2PolyAct g (d₁ + d₂) (P * Q) = su2PolyAct g d₁ P * su2PolyAct g d₂ Q := by
  conv_lhs => rw [poly_eq_sum_monomial hP, poly_eq_sum_monomial hQ]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, monomial_mul_monomial]
  rw [su2PolyAct_sum]
  simp_rw [su2PolyAct_sum]
  conv_rhs => unfold su2PolyAct
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i hi
  have hi' : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  apply Finset.sum_congr rfl; intro j hj
  have hj' : j ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [su2PolyAct_monomial g (Nat.add_le_add hi' hj')]
  have hsub : d₁ + d₂ - (i + j) = (d₁ - i) + (d₂ - j) := by omega
  rw [hsub, pow_add, pow_add, map_mul]
  ring

private lemma su2PolyAct_pow (g : SU2) {d : ℕ} {P : Polynomial ℂ} (hP : P.natDegree ≤ d) (n : ℕ) :
    su2PolyAct g (n * d) (P ^ n) = (su2PolyAct g d P) ^ n := by
  induction n with
  | zero => simp [su2PolyAct]
  | succ n ih =>
    rw [Nat.succ_mul, pow_succ, pow_succ]
    have hPn : (P ^ n).natDegree ≤ n * d :=
      le_trans natDegree_pow_le (Nat.mul_le_mul_left n hP)
    rw [su2PolyAct_mul g hPn hP, ih]

private lemma su2PolyAct_prod {ι : Type*} (g : SU2) (s : Finset ι)
    (d : ι → ℕ) (f : ι → Polynomial ℂ) (hf : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    su2PolyAct g (∑ i ∈ s, d i) (∏ i ∈ s, f i) = ∏ i ∈ s, su2PolyAct g (d i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [su2PolyAct]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have hdeg_s : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i :=
      le_trans (natDegree_finset_prod_le s f)
        (Finset.sum_le_sum (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    rw [su2PolyAct_mul g (hf a (Finset.mem_insert_self a s)) hdeg_s,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma part2 (r : ℕ) (R : RootSys r) (lam : Fin r → ℝ)
    (_hlam : IsIntegralWeight R lam)
    (x : CartanTriple r) (hx : IsRegular R x) :
    (∃ L, IsHopfLiftTable R x L) ∧
    (∀ L₁ L₂, IsHopfLiftTable R x L₁ → IsHopfLiftTable R x L₂ →
      ∀ w : WeylWord R,
        PolyProjEq (malkounPoly R L₁ (weylAct w lam)) (malkounPoly R L₂ (weylAct w lam))) ∧
    (∀ L, IsHopfLiftTable R x L → ∀ w : WeylWord R,
      malkounDeg R (weylAct w lam) = malkounDeg R lam ∧
      malkounPoly R L (weylAct w lam) ≠ 0 ∧
      (malkounPoly R L (weylAct w lam)).natDegree ≤ malkounDeg R lam) ∧
    (∀ (w : WeylWord R),
      IsRegular R (weylActTriple w x) ∧
      ∀ L L', IsHopfLiftTable R x L → IsHopfLiftTable R (weylActTriple w x) L' →
        ∀ u : WeylWord R,
          PolyProjEq (malkounPoly R L (weylAct (weylInv w ++ u) lam))
            (malkounPoly R L' (weylAct u lam))) ∧
    (∀ (g : SU2),
      IsRegular R (su2ActTriple g x) ∧
      ∀ L L', IsHopfLiftTable R x L → IsHopfLiftTable R (su2ActTriple g x) L' →
        ∀ u : WeylWord R,
          PolyProjEq (su2PolyAct g (malkounDeg R lam) (malkounPoly R L (weylAct u lam)))
            (malkounPoly R L' (weylAct u lam))) := by
  classical
  have hdeg_orbit : ∀ w : WeylWord R, malkounDeg R (weylAct w lam) = malkounDeg R lam := by
    intro w
    unfold malkounDeg
    refine Finset.sum_bij (fun α _ => weylAct (weylInv w) α) ?_ ?_ ?_ ?_
    · intro α hα; exact weylAct_mem_roots (weylInv w) hα
    · intro α₁ _ α₂ _ h
      have := congrArg (weylAct w) h
      simpa [weylAct_inv_right] using this
    · intro β hβ
      exact ⟨weylAct w β, weylAct_mem_roots w hβ, weylAct_inv_left w β⟩
    · intro α _
      rw [← posWeightExp_weylAct (weylInv w), weylAct_inv_left]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (2a1) Existence of lift table
    let L : (Fin r → ℝ) → ℂ × ℂ := fun α =>
      if hα : α ∈ R.roots then
        let h := (part1 (evalRoot α x) (hx α hα)).1
        (Classical.choose h, Classical.choose (Classical.choose_spec h))
      else (0, 0)
    refine ⟨L, fun α hα => ?_⟩
    simp only [L, dif_pos hα]
    exact Classical.choose_spec (Classical.choose_spec (part1 (evalRoot α x) (hx α hα)).1)
  · -- (2a2) Projective independence of lift table
    intro L₁ L₂ hL₁ hL₂ w
    unfold malkounPoly
    apply polyProjEq_prod
    intro α hα
    apply polyProjEq_pow
    exact (part1 (evalRoot α x) (hx α hα)).2.1
      (L₁ α).1 (L₁ α).2 (L₂ α).1 (L₂ α).2
      (hL₁ α hα).1 (hL₂ α hα).1 (hL₁ α hα).2 (hL₂ α hα).2
  · -- (2b) Constant degree, non-vanishing, degree bound
    intro L hL w
    refine ⟨hdeg_orbit w, ?_, ?_⟩
    · unfold malkounPoly
      rw [Finset.prod_ne_zero_iff]
      intro α hα
      exact pow_ne_zero _ (hopfFactor_ne_zero (hL α hα).1)
    · rw [← hdeg_orbit w]
      unfold malkounPoly malkounDeg
      refine le_trans (natDegree_finset_prod_le R.roots _) (Finset.sum_le_sum fun α _ => ?_)
      calc ((hopfFactor (L α).1 (L α).2) ^ posWeightExp α (weylAct w lam)).natDegree
          ≤ posWeightExp α (weylAct w lam) * (hopfFactor (L α).1 (L α).2).natDegree :=
            natDegree_pow_le
        _ ≤ posWeightExp α (weylAct w lam) * 1 :=
            Nat.mul_le_mul_left _ (hopfFactor_natDegree_le _ _)
        _ = posWeightExp α (weylAct w lam) := mul_one _
  · -- (2c) Weyl-equivariance
    intro w
    have hreg : IsRegular R (weylActTriple w x) := by
      intro α hα
      rw [evalRoot_weylActTriple]
      exact hx _ (weylAct_mem_roots (weylInv w) hα)
    refine ⟨hreg, fun L L' hL hL' u => ?_⟩
    unfold malkounPoly
    have hreindex : (∏ α ∈ R.roots,
        hopfFactor (L' α).1 (L' α).2 ^ posWeightExp α (weylAct u lam)) =
        ∏ β ∈ R.roots,
          hopfFactor (L' (weylAct w β)).1 (L' (weylAct w β)).2 ^
            posWeightExp β (weylAct (weylInv w ++ u) lam) := by
      refine Finset.prod_bij (fun α _ => weylAct (weylInv w) α) ?_ ?_ ?_ ?_
      · intro α hα; exact weylAct_mem_roots (weylInv w) hα
      · intro α₁ _ α₂ _ h
        have := congrArg (weylAct w) h
        simpa [weylAct_inv_right] using this
      · intro β hβ
        exact ⟨weylAct w β, weylAct_mem_roots w hβ, weylAct_inv_left w β⟩
      · intro α _
        rw [weylAct_inv_right, weylAct_append, posWeightExp_weylAct]
    rw [hreindex]
    apply polyProjEq_prod
    intro β hβ
    apply polyProjEq_pow
    have hβw : weylAct w β ∈ R.roots := weylAct_mem_roots w hβ
    have hm' : hopfMap (L' (weylAct w β)).1 (L' (weylAct w β)).2 = evalRoot β x := by
      rw [(hL' _ hβw).2, evalRoot_weylActTriple, weylAct_inv_left]
    exact (part1 (evalRoot β x) (hx β hβ)).2.1
      (L β).1 (L β).2 (L' (weylAct w β)).1 (L' (weylAct w β)).2
      (hL β hβ).1 (hL' _ hβw).1 (hL β hβ).2 hm'
  · -- (2d) SU(2)-equivariance
    intro g
    have hreg : IsRegular R (su2ActTriple g x) := by
      intro α hα
      rw [su2Ad_linear]
      obtain ⟨u, v, huv, hm⟩ := (part1 (evalRoot α x) (hx α hα)).1
      rw [← hm, ← hopfMap_su2_equiv]
      intro h0
      exact su2_pair_ne_zero g huv ((hopfMap_eq_zero_iff _ _).mp h0)
    refine ⟨hreg, fun L L' hL hL' u => ?_⟩
    rw [← hdeg_orbit u]
    unfold malkounPoly malkounDeg
    rw [su2PolyAct_prod g R.roots (fun α => posWeightExp α (weylAct u lam))
      (fun α => hopfFactor (L α).1 (L α).2 ^ posWeightExp α (weylAct u lam))
      (fun α _ => by
        calc (hopfFactor (L α).1 (L α).2 ^ posWeightExp α (weylAct u lam)).natDegree
            ≤ posWeightExp α (weylAct u lam) * (hopfFactor (L α).1 (L α).2).natDegree :=
              natDegree_pow_le
          _ ≤ posWeightExp α (weylAct u lam) * 1 :=
              Nat.mul_le_mul_left _ (hopfFactor_natDegree_le _ _)
          _ = posWeightExp α (weylAct u lam) := mul_one _)]
    apply polyProjEq_prod
    intro α hα
    have hpow : su2PolyAct g (posWeightExp α (weylAct u lam))
        (hopfFactor (L α).1 (L α).2 ^ posWeightExp α (weylAct u lam)) =
        (su2PolyAct g 1 (hopfFactor (L α).1 (L α).2)) ^ posWeightExp α (weylAct u lam) := by
      have := su2PolyAct_pow g (hopfFactor_natDegree_le (L α).1 (L α).2)
        (posWeightExp α (weylAct u lam))
      simpa using this
    rw [hpow, su2PolyAct_one]
    apply polyProjEq_pow
    have hm1 : hopfMap (g.a * (L α).1 + g.b * (L α).2)
        (-star g.b * (L α).1 + star g.a * (L α).2) = evalRoot α (su2ActTriple g x) := by
      rw [hopfMap_su2_equiv, (hL α hα).2, su2Ad_linear]
    exact (part1 (evalRoot α (su2ActTriple g x)) (hreg α hα)).2.1
      (g.a * (L α).1 + g.b * (L α).2) (-star g.b * (L α).1 + star g.a * (L α).2)
      (L' α).1 (L' α).2
      (su2_pair_ne_zero g (hL α hα).1) (hL' α hα).1 hm1 (hL' α hα).2

-- ============================================================================
-- Part 3: Root system A_{n-1}
-- ============================================================================

private lemma dot_stdBasis {n : ℕ} (i : Fin n) (v : Fin n → ℝ) :
    dot (stdBasis n i) v = v i := by
  simp only [dot, stdBasis]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma dot_rootA {n : ℕ} (i j : Fin n) (v : Fin n → ℝ) :
    dot (rootA n i j) v = v i - v j := by
  simp only [dot, rootA, sub_mul, Finset.sum_sub_distrib]
  change dot (stdBasis n i) v - dot (stdBasis n j) v = v i - v j
  rw [dot_stdBasis, dot_stdBasis]

private lemma dot_rootA_self {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    dot (rootA n i j) (rootA n i j) = 2 := by
  rw [dot_rootA]
  simp [rootA, stdBasis, hij, hij.symm]
  norm_num

private lemma rootA_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) : rootA n i j ≠ 0 := by
  intro h
  have := congrFun h i
  simp [rootA, stdBasis, hij] at this

private lemma rootRefl_rootA {n : ℕ} {i j : Fin n} (hij : i ≠ j) (v : Fin n → ℝ) :
    rootRefl (rootA n i j) v = fun k => if k = i then v j else if k = j then v i else v k := by
  funext k
  simp only [rootRefl, dot_rootA, dot_rootA_self hij]
  have h2 : 2 * (v i - v j) / 2 = v i - v j := by ring
  rw [h2]
  by_cases hki : k = i
  · subst hki; simp [rootA, stdBasis, hij]
  · by_cases hkj : k = j
    · subst hkj; simp [rootA, stdBasis, hij.symm]
    · simp [rootA, stdBasis, hki, hkj]

private lemma rootA_inj {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n} (h1 : i₁ ≠ j₁) (_h2 : i₂ ≠ j₂)
    (heq : rootA n i₁ j₁ = rootA n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hi : rootA n i₁ j₁ i₁ = 1 := by simp [rootA, stdBasis, h1]
  have hj : rootA n i₁ j₁ j₁ = -1 := by simp [rootA, stdBasis, h1.symm]
  rw [heq] at hi hj
  have hi12 : i₁ = i₂ := by
    by_contra hne
    simp only [rootA, stdBasis, hne, ite_false] at hi
    by_cases h1j2 : i₁ = j₂
    · simp [h1j2] at hi; norm_num at hi
    · simp [h1j2] at hi
  have hj12 : j₁ = j₂ := by
    by_contra hne
    simp only [rootA, stdBasis, hne, ite_false] at hj
    by_cases hj1i2 : j₁ = i₂
    · simp [hj1i2] at hj; norm_num at hj
    · simp [hj1i2] at hj
  exact ⟨hi12, hj12⟩

private lemma posWeightExp_rootA_stdBasis {n : ℕ} {i j : Fin n} (hij : i ≠ j) (k : Fin n) :
    posWeightExp (rootA n i j) (stdBasis n k) = if i = k then 1 else 0 := by
  unfold posWeightExp
  rw [dot_rootA, dot_rootA_self hij]
  have h2 : 2 * (stdBasis n k i - stdBasis n k j) / 2 = stdBasis n k i - stdBasis n k j := by ring
  rw [h2]
  by_cases hik : i = k
  · subst hik
    have hjk : j ≠ i := hij.symm
    simp [stdBasis, hjk]
  · by_cases hjk : j = k
    · subst hjk
      simp [stdBasis, hik]
      have hneg : (-1 : ℝ) = ((-1 : ℤ) : ℝ) := by norm_num
      rw [hneg, Int.floor_intCast]; decide
    · simp [stdBasis, hik, hjk]

lemma part3 (n : ℕ) (hn : 2 ≤ n) :
    ∃ (RA : RootSys n),
      RA.roots = rootsA n ∧
      IsIntegralWeight RA (stdBasis n ⟨0, by omega⟩) ∧
      (∀ k : Fin n, ∃ w : WeylWord RA, weylAct w (stdBasis n ⟨0, by omega⟩) = stdBasis n k) ∧
      (∀ k : Fin n, malkounDeg RA (stdBasis n k) = n - 1) ∧
      (∀ (x : CartanTriple n) (L : (Fin n → ℝ) → ℂ × ℂ),
        IsRegular RA x → IsHopfLiftTable RA x L →
        ∀ k : Fin n,
          malkounPoly RA L (stdBasis n k) =
            ∏ j ∈ (Finset.univ : Finset (Fin n)).erase k,
              hopfFactor (L (rootA n k j)).1 (L (rootA n k j)).2) ∧
      (n = 2 → ∀ (x : CartanTriple n) (L : (Fin n → ℝ) → ℂ × ℂ),
        IsRegular RA x → IsHopfLiftTable RA x L →
        ∀ c₁ c₂ : ℂ,
          C c₁ * malkounPoly RA L (stdBasis n ⟨0, by omega⟩) +
            C c₂ * malkounPoly RA L (stdBasis n ⟨1, by omega⟩) = 0 →
          c₁ = 0 ∧ c₂ = 0) := by
  classical
  have hmem_rootsA : ∀ α : Fin n → ℝ, α ∈ rootsA n ↔ ∃ i j : Fin n, i ≠ j ∧ α = rootA n i j := by
    intro α
    unfold rootsA
    simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and, Prod.exists]
    exact ⟨fun ⟨i, j, hij, h⟩ => ⟨i, j, hij, h.symm⟩, fun ⟨i, j, hij, h⟩ => ⟨i, j, hij, h.symm⟩⟩
  let RA : RootSys n :=
    { roots := rootsA n
      nonzero := fun α hα => by
        obtain ⟨i, j, hij, rfl⟩ := (hmem_rootsA α).mp hα
        exact rootA_ne_zero hij
      refl_mem := fun α hα β hβ => by
        obtain ⟨i, j, hij, rfl⟩ := (hmem_rootsA α).mp hα
        obtain ⟨a, b, hab, rfl⟩ := (hmem_rootsA β).mp hβ
        rw [hmem_rootsA]
        let swap : Fin n → Fin n := fun t => if t = i then j else if t = j then i else t
        have hswap_invol : ∀ t, swap (swap t) = t := by
          intro t; dsimp only [swap]
          by_cases hti : t = i
          · subst hti; simp [hij.symm]
          · by_cases htj : t = j
            · subst htj; simp
            · simp [hti, htj]
        have hswap_inj : Function.Injective swap :=
          Function.LeftInverse.injective hswap_invol
        refine ⟨swap a, swap b, fun h => hab (hswap_inj h), ?_⟩
        rw [rootRefl_rootA hij]
        funext k
        have hsw : (if k = i then rootA n a b j else if k = j then rootA n a b i else rootA n a b k) =
            rootA n a b (swap k) := by
          dsimp only [swap]; split_ifs <;> rfl
        rw [hsw]
        have hiff : ∀ t, swap k = t ↔ k = swap t := fun t =>
          ⟨fun h => by rw [← h, hswap_invol], fun h => by rw [h, hswap_invol]⟩
        simp only [rootA, stdBasis, hiff]
      pair_int := fun α hα β hβ => by
        obtain ⟨i, j, hij, rfl⟩ := (hmem_rootsA α).mp hα
        obtain ⟨a, b, _, rfl⟩ := (hmem_rootsA β).mp hβ
        rw [dot_rootA, dot_rootA_self hij]
        have h2 : 2 * (rootA n a b i - rootA n a b j) / 2 =
            rootA n a b i - rootA n a b j := by ring
        rw [h2]
        let f : Fin n → ℤ := fun t => (if t = a then 1 else 0) - (if t = b then 1 else 0)
        refine ⟨f i - f j, ?_⟩
        simp only [rootA, stdBasis, f, Int.cast_sub]
        split_ifs <;> norm_num }
  refine ⟨RA, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsIntegralWeight RA (stdBasis n 0)
    intro α hα
    obtain ⟨i, j, hij, rfl⟩ := (hmem_rootsA α).mp hα
    rw [dot_rootA, dot_rootA_self hij]
    have h2 : 2 * (stdBasis n ⟨0, by omega⟩ i - stdBasis n ⟨0, by omega⟩ j) / 2 =
        stdBasis n ⟨0, by omega⟩ i - stdBasis n ⟨0, by omega⟩ j := by ring
    rw [h2]
    refine ⟨(if i = ⟨0, by omega⟩ then 1 else 0) - (if j = ⟨0, by omega⟩ then 1 else 0), ?_⟩
    simp only [stdBasis, Int.cast_sub]
    split_ifs <;> norm_num
  · -- Weyl orbit transitivity
    intro k
    by_cases hk : k = ⟨0, by omega⟩
    · refine ⟨[], ?_⟩; simp [weylAct, hk]
    · have hmem : rootA n ⟨0, by omega⟩ k ∈ RA.roots :=
        (hmem_rootsA _).mpr ⟨⟨0, by omega⟩, k, Ne.symm hk, rfl⟩
      refine ⟨[⟨rootA n ⟨0, by omega⟩ k, hmem⟩], ?_⟩
      simp only [weylAct]
      rw [rootRefl_rootA (Ne.symm hk)]
      funext t
      simp only [stdBasis]
      by_cases ht0 : t = ⟨0, by omega⟩
      · subst ht0; simp [hk, Ne.symm hk]
      · by_cases htk : t = k
        · subst htk; simp [ht0]
        · simp [ht0, htk]
  · -- malkounDeg RA (stdBasis n k) = n - 1
    intro k
    unfold malkounDeg
    have hsum : (∑ α ∈ RA.roots, posWeightExp α (stdBasis n k)) =
        ∑ α ∈ (Finset.univ.erase k).image (fun j => rootA n k j), 1 := by
      have hsub : (Finset.univ.erase k).image (fun j => rootA n k j) ⊆ RA.roots := by
        intro α hα
        rcases Finset.mem_image.mp hα with ⟨j, hj, rfl⟩
        exact (hmem_rootsA _).mpr ⟨k, j, (Finset.mem_erase.mp hj).1.symm, rfl⟩
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro α hα
        rcases Finset.mem_image.mp hα with ⟨j, hj, rfl⟩
        rw [posWeightExp_rootA_stdBasis (Finset.mem_erase.mp hj).1.symm k]
        simp
      · intro α hα hnot
        obtain ⟨i, j, hij, rfl⟩ := (hmem_rootsA α).mp hα
        rw [posWeightExp_rootA_stdBasis hij k]
        split_ifs with hik
        · exfalso; apply hnot
          subst hik
          exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, rfl⟩
        · rfl
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_image_of_injOn]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    · intro j₁ hj₁ j₂ hj₂ heq
      exact (rootA_inj (Finset.mem_erase.mp hj₁).1.symm (Finset.mem_erase.mp hj₂).1.symm heq).2
  · -- malkounPoly RA L (stdBasis n k) = ∏ j ≠ k, hopfFactor (L (rootA n k j))
    intro x L _ _ k
    unfold malkounPoly
    have hsub : (Finset.univ.erase k).image (fun j => rootA n k j) ⊆ RA.roots := by
      intro α hα
      rcases Finset.mem_image.mp hα with ⟨j, hj, rfl⟩
      exact (hmem_rootsA _).mpr ⟨k, j, (Finset.mem_erase.mp hj).1.symm, rfl⟩
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_image]
      · apply Finset.prod_congr rfl
        intro j hj
        rw [posWeightExp_rootA_stdBasis (Finset.mem_erase.mp hj).1.symm k]
        simp
      · intro j₁ hj₁ j₂ hj₂ heq
        exact (rootA_inj (Finset.mem_erase.mp hj₁).1.symm (Finset.mem_erase.mp hj₂).1.symm heq).2
    · intro α hα hnot
      obtain ⟨i, j, hij, rfl⟩ := (hmem_rootsA α).mp hα
      rw [posWeightExp_rootA_stdBasis hij k]
      split_ifs with hik
      · exfalso; apply hnot
        subst hik
        exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, rfl⟩
      · simp
  · -- n = 2: linear independence
    intro hn2
    subst hn2
    intro x L hreg hL c₁ c₂ hlin
    have hp0 : malkounPoly RA L (stdBasis 2 ⟨0, by omega⟩) =
        hopfFactor (L (rootA 2 ⟨0, by omega⟩ ⟨1, by omega⟩)).1
          (L (rootA 2 ⟨0, by omega⟩ ⟨1, by omega⟩)).2 := by
      have hsub : (Finset.univ.erase (⟨0, by omega⟩ : Fin 2)).image
          (fun j => rootA 2 ⟨0, by omega⟩ j) ⊆ RA.roots := by
        intro α hα
        rcases Finset.mem_image.mp hα with ⟨j, hj, rfl⟩
        exact (hmem_rootsA _).mpr ⟨⟨0, by omega⟩, j, (Finset.mem_erase.mp hj).1.symm, rfl⟩
      unfold malkounPoly
      rw [← Finset.prod_subset hsub]
      · have herase : (Finset.univ : Finset (Fin 2)).erase ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
          decide
        rw [herase, Finset.image_singleton, Finset.prod_singleton,
          posWeightExp_rootA_stdBasis (by decide : (⟨0, Nat.zero_lt_two⟩ : Fin 2) ≠ ⟨1, Nat.one_lt_two⟩)]
        simp
      · intro α hα hnot
        obtain ⟨i, j, hij, rfl⟩ := (hmem_rootsA α).mp hα
        rw [posWeightExp_rootA_stdBasis hij]
        split_ifs with hik
        · exfalso; apply hnot
          subst hik
          exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, rfl⟩
        · simp
    have hp1 : malkounPoly RA L (stdBasis 2 ⟨1, by omega⟩) =
        hopfFactor (L (rootA 2 ⟨1, by omega⟩ ⟨0, by omega⟩)).1
          (L (rootA 2 ⟨1, by omega⟩ ⟨0, by omega⟩)).2 := by
      have hsub : (Finset.univ.erase (⟨1, by omega⟩ : Fin 2)).image
          (fun j => rootA 2 ⟨1, by omega⟩ j) ⊆ RA.roots := by
        intro α hα
        rcases Finset.mem_image.mp hα with ⟨j, hj, rfl⟩
        exact (hmem_rootsA _).mpr ⟨⟨1, by omega⟩, j, (Finset.mem_erase.mp hj).1.symm, rfl⟩
      unfold malkounPoly
      rw [← Finset.prod_subset hsub]
      · have herase : (Finset.univ : Finset (Fin 2)).erase ⟨1, by omega⟩ = {⟨0, by omega⟩} := by
          decide
        rw [herase, Finset.image_singleton, Finset.prod_singleton,
          posWeightExp_rootA_stdBasis (by decide : (⟨1, Nat.one_lt_two⟩ : Fin 2) ≠ ⟨0, Nat.zero_lt_two⟩)]
        simp
      · intro α hα hnot
        obtain ⟨i, j, hij, rfl⟩ := (hmem_rootsA α).mp hα
        rw [posWeightExp_rootA_stdBasis hij]
        split_ifs with hik
        · exfalso; apply hnot
          subst hik
          exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, rfl⟩
        · simp
    rw [hp0, hp1] at hlin
    set α01 := rootA 2 ⟨0, by omega⟩ ⟨1, by omega⟩
    set α10 := rootA 2 ⟨1, by omega⟩ ⟨0, by omega⟩
    have hα01 : α01 ∈ RA.roots := (hmem_rootsA _).mpr ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by decide, rfl⟩
    have hα10 : α10 ∈ RA.roots := (hmem_rootsA _).mpr ⟨⟨1, by omega⟩, ⟨0, by omega⟩, by decide, rfl⟩
    have heval_neg : evalRoot α10 x = -evalRoot α01 x := by
      funext j; simp only [evalRoot, Pi.neg_apply, α10, α01, dot_rootA]; ring
    have hanti := (part1 (evalRoot α01 x) (hreg α01 hα01)).2.2
      (L α01).1 (L α01).2 (hL α01 hα01).1 (hL α01 hα01).2
    have hproj : PolyProjEq (hopfFactor (-star (L α01).2) (star (L α01).1))
        (hopfFactor (L α10).1 (L α10).2) := by
      apply (part1 (evalRoot α10 x) (hreg α10 hα10)).2.1
      · intro h0
        apply (hL α01 hα01).1
        rcases Prod.mk.inj h0 with ⟨h1, h2⟩
        exact Prod.ext (star_eq_zero.mp h2) (star_eq_zero.mp (neg_eq_zero.mp h1))
      · exact (hL α10 hα10).1
      · rw [hanti.1, heval_neg]
      · exact (hL α10 hα10).2
    rcases hproj with ⟨c, hc, hfac⟩
    rw [hfac, ← mul_assoc, ← map_mul] at hlin
    have ⟨hc1, hc2c⟩ := hanti.2 c₁ (c₂ * c) hlin
    exact ⟨hc1, (mul_eq_zero.mp hc2c).resolve_right hc⟩

end OMA_mo_432225

theorem OMA.solution : type_of% @OMA.S_mo_432225.main :=
  ⟨OMA_mo_432225.part1, OMA_mo_432225.part2, OMA_mo_432225.part3⟩
