import OMAStatements.S_oeis_a186364_c2
import Mathlib

/-!
Completing edition of oeis-a186364.

Credit. The parent part (Gladkovskii's continued fraction) is the proof by @sobrien032, PR 65742
(merged 2026-11-29; byte-identical to the file on the upstream default branch), copied here: its
series lemmas (sin, cos, the e.g.f. and y = cos/(1 - sin) - 1) and its Jacobi-fraction tails. Changes:
the namespace is renamed and `private` is dropped.

New part. The count of cycle-up-down derangements a(n) satisfies the first-cycle recursion
a(n+1) = sum over m >= 1 of C(n,m) E(m) a(n-m), where E(m) counts down-up arrangements and satisfies
André's recursion. The e.g.f. F of E then solves 2F' = 1 + F^2 with F(0) = 1, as does
y + 1 = cos/(1 - sin) (from the parent's lemma on y), so F = y + 1; the e.g.f. A of a(n) solves
A' = A (F - 1) = A y with A(0) = 1, as does the parent's e.g.f., so they agree. Both uniqueness
arguments are coefficient by coefficient.
-/

namespace A186364Pf

open PowerSeries OMA.S_oeis_a186364_c2

abbrev Series := PowerSeries ℚ

noncomputable abbrev D := derivative ℚ

@[simp] theorem sin_constant : constantCoeff (sin ℚ) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply, sin]

@[simp] theorem cos_constant : constantCoeff (cos ℚ) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply, cos]

theorem d_sin : D (sin ℚ) = cos ℚ := by
  ext n
  rw [coeff_derivative]
  simp only [sin, cos, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  by_cases h : Even n
  · have hn : ¬ Even (n + 1) := by simp only [Nat.even_iff] at h ⊢; omega
    have he : (n + 1) / 2 = n / 2 := by
      have hm := Nat.even_iff.mp h
      omega
    rw [if_neg hn, if_pos h, he]
    have hn' : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  · have hn : Even (n + 1) := by simp only [Nat.even_iff] at h ⊢; omega
    rw [if_pos hn, if_neg h, zero_mul]

theorem d_cos : D (cos ℚ) = -sin ℚ := by
  ext n
  rw [coeff_derivative]
  simp only [sin, cos, map_neg, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  by_cases h : Even n
  · have hn : ¬ Even (n + 1) := by simp only [Nat.even_iff] at h ⊢; omega
    rw [if_neg hn, if_pos h, zero_mul, neg_zero]
  · have hn : Even (n + 1) := by simp only [Nat.even_iff] at h ⊢; omega
    have he : (n + 1) / 2 = n / 2 + 1 := by
      have hm : n % 2 ≠ 0 := by simpa only [Nat.even_iff] using h
      omega
    rw [if_pos hn, if_neg h, he, pow_succ]
    have hn' : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp

theorem sin_sq_add_cos_sq : (sin ℚ)^2 + (cos ℚ)^2 = 1 := by
  apply derivative.ext
  · rw [map_add, derivative_pow, derivative_pow, d_cos, d_sin, derivative_one]
    norm_num
    ring
  · simp

noncomputable def sineDenom : Series := 1 - sin ℚ

@[simp] theorem sineDenom_constant : constantCoeff sineDenom = 1 := by
  simp [sineDenom]

theorem sineDenom_inverse : sineDenom * sineDenom⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

theorem d_neg_exp : D (rescale (-1) (exp ℚ)) = -rescale (-1) (exp ℚ) := by
  ext n
  simp only [coeff_derivative, map_neg, coeff_rescale, coeff_exp, Algebra.algebraMap_self,
    RingHom.id_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

noncomputable def y : Series := cos ℚ * sineDenom⁻¹ - 1

@[simp] theorem y_constant : constantCoeff y = 0 := by simp [y]

@[simp] theorem egf_constant : constantCoeff egf = 1 := by
  have he : constantCoeff (rescale (-1) (exp ℚ)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_exp]
  change constantCoeff (rescale (-1) (exp ℚ) * sineDenom⁻¹) = 1
  simp [he]

theorem d_egf : D egf = egf * y := by
  change D (rescale (-1) (exp ℚ) * sineDenom⁻¹) =
    rescale (-1) (exp ℚ) * sineDenom⁻¹ * y
  simp only [Derivation.leibniz, smul_eq_mul, d_neg_exp, derivative_inv',
    sineDenom, map_sub, derivative_one, d_sin, zero_sub, y]
  ring

theorem d_y : D y = 1 + y + C (1 / 2 : ℚ) * y ^ 2 := by
  have hhalf : (2 : Series) * C (1 / 2 : ℚ) = 1 := by
    calc
      (2 : Series) * C (1 / 2 : ℚ) = C (2 * (1 / 2) : ℚ) := by
        rw [map_mul, map_ofNat]
      _ = 1 := by norm_num
  have hcos : (cos ℚ)^2 = sineDenom * (1 + sin ℚ) := by
    unfold sineDenom
    linear_combination sin_sq_add_cos_sq
  have hsq : (cos ℚ * sineDenom⁻¹)^2 = (1 + sin ℚ) * sineDenom⁻¹ := by
    rw [mul_pow, hcos, pow_two]
    linear_combination ((1 + sin ℚ) * sineDenom⁻¹) * sineDenom_inverse
  have hinv : sineDenom⁻¹ - sin ℚ * sineDenom⁻¹ = 1 := by
    simpa only [sineDenom, sub_mul, one_mul] using sineDenom_inverse
  have htwo : (2 : Series) ≠ 0 := by
    intro h
    have hc := congrArg (constantCoeff (R := ℚ)) h
    rw [map_ofNat] at hc
    norm_num at hc
  apply mul_left_cancel₀ (a := (2 : Series)) htwo
  have hderiv : D y = -(sin ℚ) * sineDenom⁻¹ +
      (cos ℚ * sineDenom⁻¹)^2 := by
    simp only [y, map_sub, derivative_one, sub_zero, Derivation.leibniz, smul_eq_mul,
      d_cos, derivative_inv', sineDenom, d_sin, zero_sub]
    ring
  rw [hderiv]
  change (2 : Series) * (-(sin ℚ) * sineDenom⁻¹ + (cos ℚ * sineDenom⁻¹)^2) =
    2 * (1 + (cos ℚ * sineDenom⁻¹ - 1) + C (1 / 2 : ℚ) *
      (cos ℚ * sineDenom⁻¹ - 1)^2)
  linear_combination hsq + hinv - (cos ℚ * sineDenom⁻¹ - 1)^2 * hhalf


/-! ### Uniqueness for two first-order equations -/

lemma riccati_unique (f g : Series) (hf : 2 * D f = 1 + f ^ 2) (hg : 2 * D g = 1 + g ^ 2)
    (h0 : constantCoeff f = constantCoeff g) : f = g := by
  have key : ∀ n, ∀ m ≤ n, coeff m f = coeff m g := by
    intro n
    induction n with
    | zero =>
      intro m hm
      have : m = 0 := by omega
      subst this
      simpa [coeff_zero_eq_constantCoeff_apply] using h0
    | succ n ih =>
      intro m hm
      rcases Nat.lt_or_ge m (n + 1) with hlt | hge
      · exact ih m (by omega)
      have hm' : m = n + 1 := by omega
      subst hm'
      have e1 := congrArg (coeff n) hf
      have e2 := congrArg (coeff n) hg
      have e3 : (coeff n) (2 * D f) = 2 * (coeff (n + 1) f * ((n : ℚ) + 1)) := by
        rw [show (2 : Series) = C (2 : ℚ) from (map_ofNat C 2).symm, coeff_C_mul, coeff_derivative]
      have e4 : (coeff n) (2 * D g) = 2 * (coeff (n + 1) g * ((n : ℚ) + 1)) := by
        rw [show (2 : Series) = C (2 : ℚ) from (map_ofNat C 2).symm, coeff_C_mul, coeff_derivative]
      rw [e3, map_add, pow_two, coeff_mul] at e1
      rw [e4, map_add, pow_two, coeff_mul] at e2
      have hs : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 f * coeff p.2 f =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 g * coeff p.2 g := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [ih p.1 (by omega), ih p.2 (by omega)]
      have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      have : coeff (n + 1) f * ((n : ℚ) + 1) = coeff (n + 1) g * ((n : ℚ) + 1) := by
        linarith
      exact mul_right_cancel₀ hn this
  exact ext fun n => key n n le_rfl

lemma linear_unique (f g h : Series) (hf : D f = f * h) (hg : D g = g * h)
    (h0 : constantCoeff f = constantCoeff g) : f = g := by
  have key : ∀ n, ∀ m ≤ n, coeff m f = coeff m g := by
    intro n
    induction n with
    | zero =>
      intro m hm
      have : m = 0 := by omega
      subst this
      simpa [coeff_zero_eq_constantCoeff_apply] using h0
    | succ n ih =>
      intro m hm
      rcases Nat.lt_or_ge m (n + 1) with hlt | hge
      · exact ih m (by omega)
      have hm' : m = n + 1 := by omega
      subst hm'
      have e1 := congrArg (coeff n) hf
      have e2 := congrArg (coeff n) hg
      rw [coeff_mul, coeff_derivative] at e1 e2
      have hs : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 f * coeff p.2 h =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 g * coeff p.2 h := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [ih p.1 (by omega)]
      have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      exact mul_right_cancel₀ hn (by rw [e1, e2, hs])
  exact ext fun n => key n n le_rfl

lemma riccati_y : 2 * D (y + 1) = 1 + (y + 1) ^ 2 := by
  have hhalf : (2 : Series) * C (1 / 2 : ℚ) = 1 := by
    rw [show (2 : Series) = C (2 : ℚ) from (map_ofNat C 2).symm, ← map_mul]
    norm_num
  rw [map_add, derivative_one, add_zero, d_y]
  linear_combination y ^ 2 * hhalf

/-! ### The zigzag series and the e.g.f. of a first-element recursion -/

noncomputable def egfOf (E : ℕ → ℚ) : Series := mk fun n => E n / (n.factorial : ℚ)

lemma coeff_sq_egfOf (E : ℕ → ℚ) (m : ℕ) :
    coeff m (egfOf E ^ 2) = (∑ k ∈ Finset.range (m + 1),
      ((m.choose k : ℕ) : ℚ) * E k * E (m - k)) / (m.factorial : ℚ) := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ m := by simp at hk; omega
  simp only [egfOf, coeff_mk]
  rw [Nat.cast_choose ℚ hk']
  have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((m - k).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (m.factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma riccati_egfOf (E : ℕ → ℚ) (h0 : E 0 = 1) (h1 : E 1 = 1)
    (hrec : ∀ m, 1 ≤ m → 2 * E (m + 1) =
      ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℕ) : ℚ) * E k * E (m - k)) :
    2 * D (egfOf E) = 1 + egfOf E ^ 2 := by
  ext m
  rw [show (2 : Series) = C (2 : ℚ) from (map_ofNat C 2).symm, coeff_C_mul, coeff_derivative, map_add,
    coeff_sq_egfOf, coeff_one]
  simp only [egfOf, coeff_mk]
  have hf : ((m + 1).factorial : ℚ) = (m + 1) * (m.factorial : ℚ) := by
    push_cast [Nat.factorial_succ]; ring
  have h3 : (m.factorial : ℚ) ≠ 0 := by positivity
  have hn : (m : ℚ) + 1 ≠ 0 := by positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [h0, h1]
    norm_num
  · rw [if_neg (by omega), zero_add, ← hrec m hm, hf]
    field_simp

noncomputable def shifted (E : ℕ → ℚ) (m : ℕ) : ℚ := if m = 0 then 0 else E m

lemma egfOf_shifted (E : ℕ → ℚ) (h0 : E 0 = 1) : egfOf (shifted E) = egfOf E - 1 := by
  ext m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [egfOf, shifted, h0]
  · simp [egfOf, shifted, coeff_one, show m ≠ 0 by omega]

lemma linear_egfOf (E a : ℕ → ℚ)
    (hrec : ∀ n, a (n + 1) =
      ∑ m ∈ Finset.range (n + 1), ((n.choose m : ℕ) : ℚ) * shifted E m * a (n - m)) :
    D (egfOf a) = egfOf a * egfOf (shifted E) := by
  ext n
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [egfOf, coeff_mk]
  have hf : ((n + 1).factorial : ℚ) = (n + 1) * (n.factorial : ℚ) := by
    push_cast [Nat.factorial_succ]; ring
  have h3 : (n.factorial : ℚ) ≠ 0 := by positivity
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  have hl : a (n + 1) / ((n + 1).factorial : ℚ) * ((n : ℚ) + 1) =
      (∑ m ∈ Finset.range (n + 1), ((n.choose m : ℕ) : ℚ) * shifted E m * a (n - m)) /
        (n.factorial : ℚ) := by
    rw [← hrec n, hf]
    field_simp
  rw [hl, Finset.sum_div]
  conv_rhs => rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simp at hk; omega
  rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hk', Nat.cast_choose ℚ hk']
  have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- The analytic half: a first-element recursion with zigzag weights gives the parent's e.g.f. -/
lemma coeff_ogf_of_rec (E a : ℕ → ℚ) (hE0 : E 0 = 1) (hE1 : E 1 = 1)
    (hErec : ∀ m, 1 ≤ m → 2 * E (m + 1) =
      ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℕ) : ℚ) * E k * E (m - k))
    (ha0 : a 0 = 1)
    (harec : ∀ n, a (n + 1) =
      ∑ m ∈ Finset.range (n + 1), ((n.choose m : ℕ) : ℚ) * shifted E m * a (n - m)) :
    ∀ n, a n = coeff n ogf := by
  have hF : egfOf E = y + 1 :=
    riccati_unique _ _ (riccati_egfOf E hE0 hE1 hErec) riccati_y
      (by rw [map_add, y_constant, map_one, ← coeff_zero_eq_constantCoeff_apply]; simp [egfOf, hE0])
  have hA : egfOf a = egf := by
    apply linear_unique _ _ y (by rw [linear_egfOf E a harec, egfOf_shifted E hE0, hF]; ring)
      d_egf
    rw [egf_constant, ← coeff_zero_eq_constantCoeff_apply]
    simp [egfOf, ha0]
  intro n
  have := congrArg (coeff n) hA
  simp only [egfOf, coeff_mk] at this
  simp only [ogf, coeff_mk, ← this]
  have h3 : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- Multiplying the EGF by powers of y gives a three-term differential recurrence. -/
noncomputable def basis (k : ℕ) : Series := egf * y ^ k

theorem d_basis_zero : D (basis 0) = basis 1 := by
  simpa [basis] using d_egf

theorem d_basis_succ (k : ℕ) :
    D (basis (k + 1)) =
      C (k + 1 : ℚ) * basis k +
      C (k + 1 : ℚ) * basis (k + 1) +
      C ((k + 3 : ℚ) / 2) * basis (k + 2) := by
  have hc : C ((k + 3 : ℚ) / 2) =
      1 + C (k + 1 : ℚ) * C (1 / 2 : ℚ) := by
    rw [← map_mul, ← map_one (C (R := ℚ)), ← map_add]
    congr 1
    ring
  rw [basis, Derivation.leibniz, derivative_pow, d_egf, d_y, hc]
  simp only [smul_eq_mul, Nat.add_sub_cancel, basis, Nat.cast_succ, map_add, map_one,
    map_natCast]
  rw [pow_succ y (k + 1), pow_succ y k]
  ring

noncomputable def ordinary (f : Series) : Series :=
  mk fun n => (n.factorial : ℚ) * coeff n f

theorem ordinary_add (f g : Series) : ordinary (f + g) = ordinary f + ordinary g := by
  ext n
  simp [ordinary, mul_add]

theorem ordinary_C_mul (a : ℚ) (f : Series) :
    ordinary (C a * f) = C a * ordinary f := by
  ext n
  simp [ordinary, coeff_C_mul]
  ring

theorem ordinary_step (f : Series) :
    ordinary f = C (constantCoeff f) + X * ordinary (D f) := by
  ext n
  cases n with
  | zero => simp [ordinary, coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp only [ordinary, coeff_mk, map_add, coeff_C, Nat.succ_ne_zero, if_false, zero_add,
      coeff_succ_X_mul, coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring

/-- Remove the initial X ^ k and k! from the ordinary series of the k-th basis element. -/
noncomputable def normalized (k : ℕ) : Series :=
  mk fun n => ((n + k).factorial : ℚ) / (k.factorial : ℚ) * coeff (n + k) (basis k)

theorem y_factor : ∃ u : Series, y = X * u ∧ constantCoeff u = 1 := by
  obtain ⟨u, hu⟩ := (PowerSeries.X_dvd_iff.mpr y_constant)
  have h := congrArg (coeff 0) d_y
  rw [coeff_derivative] at h
  norm_num at h
  have hc : coeff 1 y = 1 := by simpa [coeff_zero_eq_constantCoeff_apply] using h
  refine ⟨u, hu, ?_⟩
  rwa [hu, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at hc

theorem basis_factor (k : ℕ) :
    ∃ v : Series, basis k = X ^ k * v ∧ constantCoeff v = 1 := by
  obtain ⟨u, hu, hc⟩ := y_factor
  refine ⟨egf * u ^ k, ?_, by simp [hc]⟩
  rw [basis, hu, mul_pow]
  ring

@[simp] theorem normalized_constant (k : ℕ) : constantCoeff (normalized k) = 1 := by
  obtain ⟨v, hv, hc⟩ := basis_factor k
  rw [normalized, constantCoeff_mk, zero_add, hv]
  have h : coeff k (X ^ k * v) = 1 := by
    simpa [coeff_zero_eq_constantCoeff_apply, hc] using (coeff_X_pow_mul v k 0)
  rw [h, mul_one]
  exact div_self (by positivity)

noncomputable def factorialScalar (k : ℕ) : Series :=
  C (k.factorial : ℚ)

theorem ordinary_basis (k : ℕ) :
    ordinary (basis k) = factorialScalar k * (X ^ k * normalized k) := by
  ext n
  simp only [ordinary, factorialScalar, coeff_mk, coeff_C_mul]
  by_cases h : k ≤ n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm k d, coeff_X_pow_mul, normalized, coeff_mk]
    have hk : (k.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  · have hn : n < k := by omega
    obtain ⟨v, hv, _⟩ := basis_factor k
    rw [hv]
    have zeroBelow (f : Series) : coeff n (X ^ k * f) = 0 :=
      PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _) n hn
    rw [zeroBelow, zeroBelow, mul_zero, mul_zero]

theorem factorialScalar_succ (k : ℕ) :
    factorialScalar (k + 1) = C (k + 1 : ℚ) * factorialScalar k := by
  simp [factorialScalar, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]

theorem factorialScalar_ne_zero (k : ℕ) : factorialScalar k ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp [factorialScalar, Nat.factorial_ne_zero] at h'

noncomputable def quadraticHalf (k : ℕ) : Series :=
  C ((k + 2 : ℚ) / 2) * C (k + 1 : ℚ) * X ^ 2

theorem twice_quadraticHalf (k : ℕ) :
    2 * quadraticHalf k = quadraticTerm k := by
  unfold quadraticHalf quadraticTerm
  rw [← mul_assoc, ← mul_assoc, ← map_ofNat (C (R := ℚ)) 2, ← map_mul, ← map_mul]
  congr 2
  ring

theorem normalized_zero_eq : normalized 0 = 1 + quadraticHalf 0 * normalized 1 := by
  have h := ordinary_step (basis 0)
  rw [d_basis_zero, ordinary_basis 0, ordinary_basis 1] at h
  simpa [basis, factorialScalar, quadraticHalf, pow_two, mul_assoc] using h

theorem normalized_succ_eq (k : ℕ) :
    normalized (k + 1) = normalized k + C (k + 1 : ℚ) * X * normalized (k + 1) +
      quadraticHalf (k + 1) * normalized (k + 2) := by
  have h := ordinary_step (basis (k + 1))
  have hc : constantCoeff (basis (k + 1)) = 0 := by simp [basis, pow_succ]
  rw [hc, map_zero, zero_add, d_basis_succ, ordinary_add, ordinary_add,
    ordinary_C_mul, ordinary_C_mul, ordinary_C_mul, ordinary_basis, ordinary_basis k,
    ordinary_basis (k + 2)] at h
  have hfac := factorialScalar_succ k
  have hfac' : factorialScalar (k + 2) = C (↑(k + 1) + 1 : ℚ) * factorialScalar (k + 1) :=
    factorialScalar_succ (k + 1)
  apply mul_left_cancel₀ (a := factorialScalar (k + 1) * (X : Series)^(k + 1))
    (mul_ne_zero (factorialScalar_ne_zero _) (pow_ne_zero _ X_ne_zero))
  rw [hfac', pow_succ (X : Series) (k + 1)] at h
  rw [quadraticHalf, Nat.cast_succ]
  have hscalar : (k : ℚ) + 1 + 2 = k + 3 := by ring
  rw [hscalar, pow_two]
  rw [Nat.cast_succ] at h
  rw [pow_succ (X : Series) k] at h ⊢
  linear_combination h - X ^ k * X * normalized k * hfac

noncomputable def previous : ℕ → Series
  | 0 => 1
  | k + 1 => normalized k

@[simp] theorem previous_constant (k : ℕ) : constantCoeff (previous k) = 1 := by
  cases k <;> simp [previous]

theorem normalized_eq (k : ℕ) :
    normalized k = previous k + C (k : ℚ) * X * normalized k +
      quadraticHalf k * normalized (k + 1) := by
  cases k with
  | zero => simpa [previous] using normalized_zero_eq
  | succ k => simpa [previous, Nat.cast_succ] using normalized_succ_eq k

/-- Ratios of successive normalized series give the Jacobi fraction tails. -/
noncomputable def jacobi (k : ℕ) : Series := normalized k * (previous k)⁻¹

@[simp] theorem jacobi_constant (k : ℕ) : constantCoeff (jacobi k) = 1 := by
  simp [jacobi]

theorem jacobi_mul_previous (k : ℕ) : jacobi k * previous k = normalized k := by
  have hi := PowerSeries.inv_mul_cancel (previous k) (by simp)
  rw [jacobi, mul_assoc, hi, mul_one]

theorem jacobi_eq (k : ℕ) :
    (linearTerm k - quadraticHalf k * jacobi (k + 1)) * jacobi k = 1 := by
  have hp : previous k ≠ 0 := by
    intro h
    simpa using congrArg constantCoeff h
  apply mul_right_cancel₀ (b := previous k) hp
  rw [mul_assoc, jacobi_mul_previous, one_mul, linearTerm]
  have hn : jacobi (k + 1) * normalized k = normalized (k + 1) :=
    jacobi_mul_previous (k + 1)
  linear_combination normalized_eq k - quadraticHalf k * hn

noncomputable def tails (k : ℕ) : Series := linearTerm k * jacobi k

@[simp] theorem linearTerm_constant (k : ℕ) : constantCoeff (linearTerm k) = 1 := by
  simp [linearTerm]


/-! ### The combinatorial half -/

/-! Down-up arrangements as lists, and André's recursion by splitting at the largest entry. -/

section Comb

open Equiv Function

noncomputable def P (S : Finset ℕ) : Finset (List ℕ) := S.toList.permutations.toFinset

theorem memP {S : Finset ℕ} {l : List ℕ} : l ∈ P S ↔ l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ S := by
  unfold P
  rw [List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    refine ⟨h.nodup_iff.2 S.nodup_toList, fun x => ?_⟩
    rw [h.mem_iff, Finset.mem_toList]
  · rintro ⟨hl, hx⟩
    exact (List.perm_ext_iff_of_nodup hl S.nodup_toList).2 (fun x => by rw [hx, Finset.mem_toList])

/-- Alternating lists: flag `true` means the next step goes up. -/
def altB : Bool → List ℕ → Bool
  | _, [] => true
  | _, [_] => true
  | b, x :: y :: t => (if b then decide (x < y) else decide (y < x)) && altB (!b) (y :: t)

def flag (b : Bool) (k : ℕ) : Bool := if Even k then b else !b

lemma flag_succ (b : Bool) (k : ℕ) : flag b (k + 1) = flag (!b) k := by
  unfold flag
  by_cases h : Even k
  · have : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.2 h
    simp [h, this]
  · have : Even (k + 1) := by rw [Nat.even_add_one]; exact h
    simp [h, this]

lemma altB_false_max {M : ℕ} {R : List ℕ} (hR : ∀ r ∈ R, r < M) :
    altB false (M :: R) = altB true R := by
  cases R with
  | nil => rfl
  | cons r t =>
    simp only [altB, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    simp [hR r (by simp)]

lemma altB_split (x : ℕ) (R : List ℕ) : ∀ (L : List ℕ) (b : Bool),
    altB b (L ++ x :: R) = (altB b (L ++ [x]) && altB (flag b L.length) (x :: R))
  | [], b => by simp [altB, flag]
  | [a], b => by
    simp only [List.cons_append, List.nil_append, altB, Bool.and_true, List.length_singleton]
    rw [show flag b 1 = !b by simp [flag]]
  | a :: c :: L, b => by
    simp only [List.cons_append, altB, List.length_cons]
    have ih := altB_split x R (c :: L) (!b)
    simp only [List.cons_append, List.length_cons] at ih
    rw [ih]
    simp only [flag_succ, Bool.not_not, Bool.and_assoc]

lemma altB_snoc_max (x : ℕ) : ∀ (L : List ℕ) (b : Bool), (∀ a ∈ L, a < x) →
    altB b (L ++ [x]) = (altB b L && (L = [] || flag b (L.length - 1)))
  | [], b, _ => by simp [altB]
  | [a], b, h => by
    have : a < x := h a (by simp)
    cases b <;> simp [altB, flag, this, this.le]
  | a :: c :: L, b, h => by
    simp only [List.cons_append, altB, List.length_cons]
    have ih := altB_snoc_max x (c :: L) (!b) (fun y hy => h y (by simp_all))
    simp only [List.cons_append, List.length_cons] at ih
    rw [ih]
    have e : L.length + 1 + 1 - 1 = (L.length + 1 - 1) + 1 := by omega
    rw [e, flag_succ]
    simp [Bool.and_assoc]


lemma flag_not (b : Bool) (k : ℕ) : flag (!b) k = !(flag b k) := by
  unfold flag; split_ifs <;> simp

noncomputable def U (b : Bool) (S : Finset ℕ) : ℕ := ((P S).filter (fun l => altB b l = true)).card

def pre (M : ℕ) (l : List ℕ) : Finset ℕ := (l.take (l.idxOf M)).toFinset

lemma split_facts {S : Finset ℕ} {M : ℕ} {s t : List ℕ} (h : s ++ M :: t ∈ P S) :
    M ∉ s ∧ M ∉ t ∧ pre M (s ++ M :: t) = s.toFinset ∧
      List.take (List.idxOf M (s ++ M :: t)) (s ++ M :: t) = s ∧
      List.drop (List.idxOf M (s ++ M :: t) + 1) (s ++ M :: t) = t := by
  have hnd := (memP.1 h).1
  have hs : M ∉ s := by
    intro hm
    rw [List.nodup_append] at hnd
    exact hnd.2.2 M hm M (by simp) rfl
  have ht : M ∉ t := by
    intro hm
    have := (List.nodup_append.1 hnd).2.1
    exact (List.nodup_cons.1 this).1 hm
  have hidx : List.idxOf M (s ++ M :: t) = s.length := by
    rw [List.idxOf_append_of_notMem hs, List.idxOf_cons_self, add_zero]
  refine ⟨hs, ht, ?_, ?_, ?_⟩
  · unfold pre; rw [hidx, List.take_left' rfl]
  · rw [hidx, List.take_left' rfl]
  · rw [hidx, show s.length + 1 = (s ++ [M]).length by simp,
      show s ++ M :: t = (s ++ [M]) ++ t by simp, List.drop_left]

lemma glue_mem {S T : Finset ℕ} {M : ℕ} (hM : M ∈ S) (hT : T ⊆ S.erase M) {L R : List ℕ}
    (hL : L ∈ P T) (hR : R ∈ P (S.erase M \ T)) : L ++ M :: R ∈ P S := by
  rw [memP] at hL hR ⊢
  refine ⟨?_, fun x => ?_⟩
  · rw [List.nodup_append]
    refine ⟨hL.1, List.nodup_cons.2 ⟨fun h => by simpa using (hR.2 M).1 h, hR.1⟩, ?_⟩
    intro a ha c hc hac
    subst hac
    have haT := (hL.2 a).1 ha
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · simpa using hT haT
    · have := (hR.2 a).1 hc
      simp [haT] at this
  · simp only [List.mem_append, List.mem_cons, hL.2, hR.2, Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro (h | rfl | h)
      · exact (Finset.mem_erase.1 (hT h)).2
      · exact hM
      · exact h.1.2
    · intro hx
      by_cases hxM : x = M
      · exact Or.inr (Or.inl hxM)
      · by_cases hxT : x ∈ T
        · exact Or.inl hxT
        · exact Or.inr (Or.inr ⟨⟨hxM, hx⟩, hxT⟩)


lemma toFinset_of_memP {S : Finset ℕ} {l : List ℕ} (h : l ∈ P S) : l.toFinset = S := by
  ext x; rw [List.mem_toFinset, (memP.1 h).2]

lemma length_of_memP {S : Finset ℕ} {l : List ℕ} (h : l ∈ P S) : l.length = S.card := by
  rw [← toFinset_of_memP h, List.toFinset_card_of_nodup (memP.1 h).1]

lemma flag_pred (b : Bool) {k : ℕ} (hk : 1 ≤ k) : flag b (k - 1) = !(flag b k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, flag_succ, flag_not, Bool.not_not]

lemma altB_glue (b : Bool) {M : ℕ} {L R : List ℕ} (hL : ∀ a ∈ L, a < M) (hR : ∀ r ∈ R, r < M)
    (hf : flag b L.length = false) : altB b (L ++ M :: R) = (altB b L && altB true R) := by
  rw [altB_split, altB_snoc_max M L b hL, hf, altB_false_max hR]
  cases L with
  | nil => simp
  | cons a L =>
    have h1 : 1 ≤ (a :: L).length := by simp
    rw [flag_pred b h1, hf]
    simp

lemma lt_of_mem {S : Finset ℕ} {M : ℕ} (hmax : ∀ x ∈ S, x ≤ M) {l : List ℕ} (hl : l.Nodup)
    (hsub : ∀ x ∈ l, x ∈ S) (hM : M ∉ l) : ∀ x ∈ l, x < M := by
  intro x hx
  have := hmax x (hsub x hx)
  have : x ≠ M := fun h => hM (h ▸ hx)
  omega

lemma fiber_card (b : Bool) {S : Finset ℕ} {M : ℕ} (hM : M ∈ S) (hmax : ∀ x ∈ S, x ≤ M)
    (h2 : 2 ≤ S.card) {T : Finset ℕ} (hT : T ⊆ S.erase M) :
    ((P S).filter (fun l => altB b l = true ∧ pre M l = T)).card =
      if flag b T.card = false then U b T * U true (S.erase M \ T) else 0 := by
  split_ifs with hf
  · unfold U
    rw [← Finset.card_product]
    symm
    apply Finset.card_nbij' (fun p => p.1 ++ M :: p.2)
      (fun l => (l.take (l.idxOf M), l.drop (l.idxOf M + 1)))
    · rintro ⟨L, R⟩ hp
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨⟨hL, hLa⟩, ⟨hR, hRa⟩⟩ := hp
      have hg := glue_mem hM hT hL hR
      obtain ⟨_, _, hpre, _, _⟩ := split_facts hg
      simp only [Finset.mem_coe, Finset.mem_filter]
      refine ⟨hg, ?_, ?_⟩
      · have hLM : ∀ a ∈ L, a < M := by
          intro a ha
          have haT := ((memP.1 hL).2 a).1 ha
          have h' := Finset.mem_erase.1 (hT haT)
          have := hmax a h'.2
          omega
        have hRM : ∀ r ∈ R, r < M := by
          intro r hr
          have hr' := ((memP.1 hR).2 r).1 hr
          simp only [Finset.mem_sdiff, Finset.mem_erase] at hr'
          have := hmax r hr'.1.2
          omega
        rw [altB_glue b hLM hRM (by rw [length_of_memP hL]; exact hf), hLa, hRa]
        rfl
      · rw [hpre, toFinset_of_memP hL]
    · intro l hl
      simp only [Finset.mem_coe, Finset.mem_filter] at hl
      obtain ⟨hlP, hla, hlpre⟩ := hl
      have hMl : M ∈ l := ((memP.1 hlP).2 M).2 hM
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hMl
      obtain ⟨hs, ht, hpre, htake, hdrop⟩ := split_facts hlP
      simp only [htake, hdrop]
      have hnd := (memP.1 hlP).1
      have hsnd : s.Nodup := (List.nodup_append.1 hnd).1
      have htnd : t.Nodup := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).2
      have hsT : s ∈ P T := by
        rw [memP]
        refine ⟨hsnd, fun x => ?_⟩
        rw [← hlpre, hpre, List.mem_toFinset]
      have htT : t ∈ P (S.erase M \ T) := by
        rw [memP]
        refine ⟨htnd, fun x => ?_⟩
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        rw [← hlpre, hpre, List.mem_toFinset]
        constructor
        · intro hx
          refine ⟨⟨fun h => ht (h ▸ hx), ((memP.1 hlP).2 x).1 (by simp [hx])⟩, fun hxs => ?_⟩
          exact (List.nodup_append.1 hnd).2.2 x hxs x (by simp [hx]) rfl
        · rintro ⟨⟨hxM, hxS⟩, hxs⟩
          have := ((memP.1 hlP).2 x).2 hxS
          simp only [List.mem_append, List.mem_cons] at this
          rcases this with h | h | h
          · exact absurd h hxs
          · exact absurd h hxM
          · exact h
      have hsub : ∀ x ∈ s ++ M :: t, x ∈ S := fun x hx => ((memP.1 hlP).2 x).1 hx
      have hsM := lt_of_mem hmax hsnd (fun x hx => hsub x (by simp [hx])) hs
      have htM := lt_of_mem hmax htnd (fun x hx => hsub x (by simp [hx])) ht
      rw [altB_glue b hsM htM (by rw [length_of_memP hsT]; exact hf)] at hla
      simp only [Bool.and_eq_true] at hla
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter]
      exact ⟨⟨hsT, hla.1⟩, ⟨htT, hla.2⟩⟩
    · rintro ⟨L, R⟩ hp
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨_, _, _, htake, hdrop⟩ := split_facts (glue_mem hM hT hp.1.1 hp.2.1)
      simp only [htake, hdrop]
    · intro l hl
      simp only [Finset.mem_coe, Finset.mem_filter] at hl
      have hMl : M ∈ l := ((memP.1 hl.1).2 M).2 hM
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hMl
      obtain ⟨_, _, _, htake, hdrop⟩ := split_facts hl.1
      simp only [htake, hdrop]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l hlP ⟨hla, hlpre⟩
    have hMl : M ∈ l := ((memP.1 hlP).2 M).2 hM
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hMl
    obtain ⟨hs, ht, hpre, _, _⟩ := split_facts hlP
    have hnd := (memP.1 hlP).1
    have hsnd : s.Nodup := (List.nodup_append.1 hnd).1
    have htnd : t.Nodup := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).2
    have hsub : ∀ x ∈ s ++ M :: t, x ∈ S := fun x hx => ((memP.1 hlP).2 x).1 hx
    have hsM := lt_of_mem hmax hsnd (fun x hx => hsub x (by simp [hx])) hs
    have htM := lt_of_mem hmax htnd (fun x hx => hsub x (by simp [hx])) ht
    have hslen : s.length = T.card := by
      rw [← hlpre, hpre, List.toFinset_card_of_nodup hsnd]
    have hft : flag b s.length = true := by
      rw [hslen]; simpa using hf
    rw [altB_split, altB_snoc_max M s b hsM, hft] at hla
    cases t with
    | cons r t =>
      have hr := htM r (by simp)
      simp [altB, hr.not_gt] at hla
    | nil =>
      have hlen := length_of_memP hlP
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      cases s with
      | nil => simp at hlen; omega
      | cons a s =>
        have h1 : 1 ≤ (a :: s).length := by simp
        rw [flag_pred b h1, hft] at hla
        simp at hla


lemma U_split (b : Bool) {S : Finset ℕ} {M : ℕ} (hM : M ∈ S) (hmax : ∀ x ∈ S, x ≤ M)
    (h2 : 2 ≤ S.card) :
    U b S = ∑ T ∈ (S.erase M).powerset,
      (if flag b T.card = false then U b T * U true (S.erase M \ T) else 0) := by
  have hmaps : Set.MapsTo (pre M) ↑((P S).filter (fun l => altB b l = true))
      ↑((S.erase M).powerset) := by
    intro l hl
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl
    have hMl : M ∈ l := ((memP.1 hl.1).2 M).2 hM
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hMl
    obtain ⟨hs, _, hpre, _, _⟩ := split_facts hl.1
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
    rw [hpre]
    intro x hx
    rw [List.mem_toFinset] at hx
    rw [Finset.mem_erase]
    exact ⟨fun h => hs (h ▸ hx), ((memP.1 hl.1).2 x).1 (by simp [hx])⟩
  unfold U
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.filter_filter]
  exact fiber_card b hM hmax h2 (Finset.mem_powerset.1 hT)

lemma memP_single (x : ℕ) (l : List ℕ) : l ∈ P {x} ↔ l = [x] := by
  rw [memP]
  constructor
  · rintro ⟨hnd, hl⟩
    have hsub : ∀ y ∈ l, y = x := fun y hy => by simpa using (hl y).1 hy
    have hx : x ∈ l := (hl x).2 (by simp)
    cases l with
    | nil => simp at hx
    | cons a t =>
      cases t with
      | nil => simp [hsub a (by simp)]
      | cons c t =>
        have h1 := hsub a (by simp)
        have h2 := hsub c (by simp)
        simp [h1, h2] at hnd
  · rintro rfl
    simp

lemma U_single (b : Bool) (x : ℕ) : U b {x} = 1 := by
  unfold U
  rw [Finset.card_eq_one]
  refine ⟨[x], ?_⟩
  ext l
  simp only [Finset.mem_filter, memP_single, Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · rintro rfl; exact ⟨rfl, rfl⟩

lemma U_invariant : ∀ (n : ℕ) (b : Bool) (S : Finset ℕ), S.card = n → U b S = U b (Finset.range n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b S hS
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · rw [Finset.card_eq_zero] at hS
        subst hS
        rfl
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hS
        rw [U_single, show Finset.range 1 = {0} by rfl, U_single]
    · have hne : S.Nonempty := Finset.card_pos.1 (by omega)
      have key : ∀ (W : Finset ℕ) (M : ℕ), M ∈ W → (∀ x ∈ W, x ≤ M) → W.card = n →
          U b W = ∑ k ∈ Finset.range (n - 1 + 1), (n - 1).choose k •
            (if flag b k = false then U b (Finset.range k) * U true (Finset.range (n - 1 - k))
              else 0) := by
        intro W M hM hmax hW
        rw [U_split b hM hmax (by omega)]
        have hcard : (W.erase M).card = n - 1 := by rw [Finset.card_erase_of_mem hM, hW]
        rw [← hcard]
        rw [← Finset.sum_powerset_apply_card (fun k =>
          if flag b k = false then U b (Finset.range k) * U true (Finset.range ((W.erase M).card - k))
            else 0)]
        apply Finset.sum_congr rfl
        intro T hT
        have hTs := Finset.mem_powerset.1 hT
        have hTc : T.card < n := by
          have := Finset.card_le_card hTs
          omega
        split_ifs with hf
        · rw [ih T.card hTc b T rfl]
          have hc2 : (W.erase M \ T).card = (W.erase M).card - T.card := Finset.card_sdiff_of_subset hTs
          rw [ih _ (by omega) true _ hc2]
        · rfl
      rw [key S (S.max' hne) (S.max'_mem hne) (fun x hx => S.le_max' x hx) hS,
        key (Finset.range n) (n - 1) (by simp; omega) (fun x hx => by simp at hx; omega)
          (Finset.card_range n)]

/-- Reflection x ↦ n - 1 - x on lists of entries below n. -/
lemma altB_reflect (n : ℕ) : ∀ (l : List ℕ) (b : Bool), (∀ x ∈ l, x < n) →
    altB (!b) (l.map (fun x => n - 1 - x)) = altB b l
  | [], b, _ => rfl
  | [a], b, _ => rfl
  | a :: c :: t, b, h => by
    have ha := h a (by simp)
    have hc := h c (by simp)
    have ih := altB_reflect n (c :: t) (!b) (fun x hx => h x (by simp_all))
    simp only [List.map_cons, altB, Bool.not_not] at ih ⊢
    rw [ih]
    have k1 : (n - 1 - a < n - 1 - c ↔ c < a) := by omega
    have k2 : (n - 1 - c < n - 1 - a ↔ a < c) := by omega
    cases b <;> simp [k1, k2]

lemma U_flip (n : ℕ) (b : Bool) : U b (Finset.range n) = U (!b) (Finset.range n) := by
  unfold U
  have hin : ∀ l ∈ P (Finset.range n), ∀ x ∈ l, x < n := fun l hl x hx => by
    simpa using ((memP.1 hl).2 x).1 hx
  have hmap : ∀ l ∈ P (Finset.range n), l.map (fun x => n - 1 - x) ∈ P (Finset.range n) := by
    intro l hl
    rw [memP] at hl ⊢
    refine ⟨?_, fun x => ?_⟩
    · apply List.Nodup.map_on _ hl.1
      intro x hx y hy hxy
      have := hin l (memP.2 hl) x hx
      have := hin l (memP.2 hl) y hy
      omega
    · simp only [List.mem_map, Finset.mem_range]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have := hin l (memP.2 hl) y hy
        omega
      · intro hx
        refine ⟨n - 1 - x, (hl.2 _).2 (by simp; omega), by omega⟩
  have hinv : ∀ l ∈ P (Finset.range n),
      (l.map (fun x => n - 1 - x)).map (fun x => n - 1 - x) = l := by
    intro l hl
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l]
    apply List.map_congr_left
    intro x hx
    have := hin l hl x hx
    simp only [Function.comp_apply, id_eq]
    omega
  apply Finset.card_nbij' (fun l => l.map (fun x => n - 1 - x)) (fun l => l.map (fun x => n - 1 - x))
  · intro l hl
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl ⊢
    exact ⟨hmap l hl.1, by rw [altB_reflect n l b (hin l hl.1), hl.2]⟩
  · intro l hl
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl ⊢
    refine ⟨hmap l hl.1, ?_⟩
    rw [← altB_reflect n _ b (hin _ (hmap l hl.1)), hinv l hl.1, hl.2]
  · intro l hl
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl
    exact hinv l hl.1
  · intro l hl
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl
    exact hinv l hl.1

/-- Euler zigzag numbers: down-up arrangements of {0, ..., m-1}. -/
noncomputable def alt (m : ℕ) : ℕ := U false (Finset.range m)

lemma U_eq_alt (b : Bool) (S : Finset ℕ) : U b S = alt S.card := by
  rw [U_invariant S.card b S rfl, alt]
  cases b
  · rfl
  · rw [U_flip]; rfl

lemma alt_andre (m : ℕ) (hm : 1 ≤ m) :
    2 * alt (m + 1) = ∑ k ∈ Finset.range (m + 1), m.choose k * alt k * alt (m - k) := by
  have hM : m ∈ Finset.range (m + 1) := by simp
  have hmax : ∀ x ∈ Finset.range (m + 1), x ≤ m := fun x hx => by simp at hx; omega
  have h2 : 2 ≤ (Finset.range (m + 1)).card := by simp; omega
  have herase : (Finset.range (m + 1)).erase m = Finset.range m := by
    ext x; simp; omega
  have e1 : 2 * alt (m + 1) = U false (Finset.range (m + 1)) + U true (Finset.range (m + 1)) := by
    rw [U_eq_alt, U_eq_alt, Finset.card_range]; ring
  rw [e1, U_split false hM hmax h2, U_split true hM hmax h2, herase, ← Finset.sum_add_distrib]
  have hcm : (Finset.range m).card = m := Finset.card_range m
  have : ∀ T ∈ (Finset.range m).powerset,
      ((if flag false T.card = false then U false T * U true (Finset.range m \ T) else 0) +
        (if flag true T.card = false then U true T * U true (Finset.range m \ T) else 0)) =
      (fun k => alt k * alt (m - k)) T.card := by
    intro T hT
    have hTs := Finset.mem_powerset.1 hT
    have hc2 : (Finset.range m \ T).card = m - T.card := by
      rw [Finset.card_sdiff_of_subset hTs, hcm]
    rw [U_eq_alt, U_eq_alt, U_eq_alt, hc2]
    have hft : flag true T.card = !(flag false T.card) := by
      rw [show true = !false by rfl, flag_not]
    rw [hft]
    cases flag false T.card <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_powerset_apply_card (f := fun k => alt k * alt (m - k)), hcm]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_eq_mul]
  ring



variable {α : Type*} [Fintype α] [DecidableEq α]

lemma per_pos (σ : Perm α) (x : α) : 0 < minimalPeriod σ x :=
  minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)

lemma pow_mod_per (σ : Perm α) (x : α) (n : ℕ) : (σ ^ (n % minimalPeriod σ x)) x = (σ ^ n) x := by
  rw [Perm.coe_pow, Perm.coe_pow, iterate_mod_minimalPeriod_eq]

/-- The orbit of `x`, as the list x, σ x, σ² x, ... up to the period. -/
noncomputable def orb (σ : Perm α) (x : α) : List α := (List.range (minimalPeriod σ x)).map (fun i => (σ ^ i) x)

lemma orb_length (σ : Perm α) (x : α) : (orb σ x).length = minimalPeriod σ x := by simp [orb]

lemma orb_get (σ : Perm α) (x : α) (i : ℕ) (h : i < (orb σ x).length) :
    (orb σ x)[i] = (σ ^ i) x := by simp [orb]

lemma orb_nodup (σ : Perm α) (x : α) : (orb σ x).Nodup := by
  unfold orb
  rw [List.nodup_map_iff_inj_on (List.nodup_range)]
  intro i hi j hj hij
  simp only [List.mem_range] at hi hj
  rw [Perm.coe_pow, Perm.coe_pow] at hij
  exact iterate_injOn_Iio_minimalPeriod hi hj hij

lemma mem_orb (σ : Perm α) (x y : α) : y ∈ orb σ x ↔ ∃ n, (σ ^ n) x = y := by
  unfold orb
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n % minimalPeriod σ x, Nat.mod_lt _ (per_pos σ x), pow_mod_per σ x n⟩

lemma orb_apply_mem (σ : Perm α) (x y : α) (h : y ∈ orb σ x) : σ y ∈ orb σ x := by
  rw [mem_orb] at h ⊢
  obtain ⟨n, rfl⟩ := h
  exact ⟨n + 1, by rw [pow_succ', Perm.mul_apply]⟩

lemma orb_of_apply_mem (σ : Perm α) (x y : α) (h : σ y ∈ orb σ x) : y ∈ orb σ x := by
  rw [mem_orb] at h ⊢
  obtain ⟨n, hn⟩ := h
  refine ⟨n + (minimalPeriod σ x - 1), ?_⟩
  apply σ.injective
  rw [← Perm.mul_apply, ← pow_succ', ← hn]
  have hp := per_pos σ x
  rw [show n + (minimalPeriod σ x - 1) + 1 = n + minimalPeriod σ x by omega, pow_add,
    Perm.mul_apply]
  congr 1
  rw [Perm.coe_pow]
  exact iterate_minimalPeriod

lemma formPerm_orb (σ : Perm α) (x y : α) (h : y ∈ orb σ x) : (orb σ x).formPerm y = σ y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  rw [List.formPerm_apply_getElem _ (orb_nodup σ x), orb_get, orb_get, orb_length, pow_mod_per,
    pow_succ', Perm.mul_apply]

lemma formPerm_inv_notMem {l : List α} {z : α} (h : z ∉ l) : l.formPerm⁻¹ z = z := by
  rw [Perm.inv_eq_iff_eq, List.formPerm_apply_of_notMem h]

/-- The rest of `σ` after removing the cycle through `x`. -/
noncomputable def rest (σ : Perm α) (x : α) : Perm α := (orb σ x).formPerm⁻¹ * σ

lemma rest_mem (σ : Perm α) (x y : α) (h : y ∈ orb σ x) : rest σ x y = y := by
  rw [rest, Perm.mul_apply, ← formPerm_orb σ x y h]
  exact Equiv.symm_apply_apply _ _

lemma rest_notMem (σ : Perm α) (x y : α) (h : y ∉ orb σ x) : rest σ x y = σ y := by
  rw [rest, Perm.mul_apply]
  exact formPerm_inv_notMem (fun h' => h (orb_of_apply_mem σ x y h'))

lemma pow_notMem (σ : Perm α) (x y : α) (h : y ∉ orb σ x) (k : ℕ) :
    (σ ^ k) y ∉ orb σ x ∧ (rest σ x ^ k) y = (σ ^ k) y := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih.2]
    refine ⟨fun h' => ih.1 (orb_of_apply_mem σ x _ h'), rest_notMem σ x _ ih.1⟩

lemma period_congr {f g : Perm α} {y : α} (h : ∀ k : ℕ, (f ^ k) y = (g ^ k) y) :
    minimalPeriod f y = minimalPeriod g y := by
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro n
  simp only [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow, h]

lemma rest_period_notMem (σ : Perm α) (x y : α) (h : y ∉ orb σ x) :
    minimalPeriod (rest σ x) y = minimalPeriod σ y :=
  period_congr (fun k => (pow_notMem σ x y h k).2)

lemma rest_pow_mem (σ : Perm α) (x y : α) (h : y ∈ orb σ x) (k : ℕ) : (rest σ x ^ k) y = y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, ih, rest_mem σ x y h]

lemma rest_period_mem (σ : Perm α) (x y : α) (h : y ∈ orb σ x) :
    minimalPeriod (rest σ x) y = 1 := by
  rw [minimalPeriod_eq_one_iff_isFixedPt]
  exact rest_mem σ x y h


lemma glue_pow (l : List α) (hl : l.Nodup) (h0 : 0 < l.length) (τ : Perm α)
    (hτ : ∀ y ∈ l, τ y = y) (k : ℕ) :
    ((l.formPerm * τ) ^ k) l[0] = l[k % l.length]'(Nat.mod_lt _ h0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, Perm.mul_apply, hτ _ (List.getElem_mem _),
      List.formPerm_apply_getElem _ hl]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

lemma glue_period (l : List α) (hl : l.Nodup) (h0 : 0 < l.length) (τ : Perm α)
    (hτ : ∀ y ∈ l, τ y = y) : minimalPeriod (l.formPerm * τ) l[0] = l.length := by
  have key : ∀ n, IsPeriodicPt (l.formPerm * τ) n l[0] ↔ l.length ∣ n := by
    intro n
    rw [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow, glue_pow l hl h0 τ hτ n,
      hl.getElem_inj_iff, Nat.dvd_iff_mod_eq_zero]
  apply Nat.dvd_antisymm
  · exact isPeriodicPt_iff_minimalPeriod_dvd.1 ((key _).2 dvd_rfl)
  · exact (key _).1 (isPeriodicPt_minimalPeriod _ _)

lemma glue_orb (l : List α) (hl : l.Nodup) (h0 : 0 < l.length) (τ : Perm α)
    (hτ : ∀ y ∈ l, τ y = y) : orb (l.formPerm * τ) l[0] = l := by
  apply List.ext_getElem
  · rw [orb_length, glue_period l hl h0 τ hτ]
  · intro i h1 h2
    rw [orb_get, glue_pow l hl h0 τ hτ]
    congr 1
    exact Nat.mod_eq_of_lt h2

lemma rest_glue (l : List α) (hl : l.Nodup) (h0 : 0 < l.length) (τ : Perm α)
    (hτ : ∀ y ∈ l, τ y = y) : rest (l.formPerm * τ) l[0] = τ := by
  rw [rest, glue_orb l hl h0 τ hτ, ← mul_assoc, inv_mul_cancel, one_mul]

lemma glue_rest (σ : Perm α) (x : α) : (orb σ x).formPerm * rest σ x = σ := by
  rw [rest, ← mul_assoc, mul_inv_cancel, one_mul]

lemma orb_zero (σ : Perm α) (x : α) (h : 0 < (orb σ x).length) : (orb σ x)[0] = x := by
  rw [orb_get]; rfl

/-! Alternation by index. -/

lemma altB_iff : ∀ (l : List ℕ) (b : Bool), altB b l = true ↔
    ∀ i (h : i + 1 < l.length), (flag b i = true → l[i] < l[i + 1]) ∧
      (flag b i = false → l[i + 1] < l[i])
  | [], b => by simp [altB]
  | [a], b => by simp [altB]
  | a :: c :: t, b => by
    rw [altB, Bool.and_eq_true, altB_iff (c :: t) (!b)]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      cases i with
      | zero =>
        cases b <;> simp_all [flag]
      | succ i =>
        have := h2 i (by simpa using hi)
        rw [flag_succ]
        simpa using this
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · have := h 0 (by simp)
        cases b <;> simp_all [flag]
      · have := h (i + 1) (by simpa using hi)
        rw [flag_succ] at this
        simpa using this


lemma flag_true_iff (i : ℕ) : flag true i = true ↔ Even i := by
  unfold flag; split_ifs with h <;> simp [h]

lemma flag_true_false_iff (i : ℕ) : flag true i = false ↔ Odd i := by
  unfold flag; split_ifs with h <;> simp [h, Nat.not_even_iff_odd.symm]

lemma alt_orb_iff {N : ℕ} (σ : Perm (Fin N)) (x : Fin N) :
    altB true ((orb σ x).map Fin.val) = true ↔
      ∀ i : ℕ, i + 1 < minimalPeriod σ x →
        (Even i → (σ ^ i) x < (σ ^ (i + 1)) x) ∧ (Odd i → (σ ^ (i + 1)) x < (σ ^ i) x) := by
  rw [altB_iff]
  simp only [List.length_map, orb_length, List.getElem_map, flag_true_iff, flag_true_false_iff]
  constructor
  · intro h i hi
    have := h i hi
    rw [orb_get, orb_get] at this
    exact ⟨fun he => Fin.lt_def.2 (this.1 he), fun ho => Fin.lt_def.2 (this.2 ho)⟩
  · intro h i hi
    have := h i hi
    rw [orb_get, orb_get]
    exact ⟨fun he => Fin.lt_def.1 (this.1 he), fun ho => Fin.lt_def.1 (this.2 ho)⟩

lemma maps_S {N : ℕ} {σ : Perm (Fin N)} {S : Finset (Fin N)} (hfix : ∀ y ∉ S, σ y = y) :
    ∀ y ∈ S, σ y ∈ S := by
  intro y hy
  by_contra h
  have e := σ.injective (hfix _ h)
  rw [e] at h
  exact h hy

lemma pow_S {N : ℕ} {σ : Perm (Fin N)} {S : Finset (Fin N)} (hfix : ∀ y ∉ S, σ y = y) :
    ∀ k : ℕ, ∀ y ∈ S, (σ ^ k) y ∈ S := by
  intro k
  induction k with
  | zero => intro y hy; simpa using hy
  | succ k ih => intro y hy; rw [pow_succ', Perm.mul_apply]; exact maps_S hfix _ (ih y hy)

lemma back_to {N : ℕ} (σ : Perm (Fin N)) (x y : Fin N) (h : y ∈ orb σ x) :
    ∃ k, (σ ^ k) y = x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  rw [orb_get]
  rw [orb_length] at hi
  refine ⟨minimalPeriod σ x - i, ?_⟩
  rw [← Perm.mul_apply, ← pow_add, show minimalPeriod σ x - i + i = minimalPeriod σ x by omega,
    Perm.coe_pow]
  exact iterate_minimalPeriod

lemma UD_split {N : ℕ} (σ : Perm (Fin N)) (S : Finset (Fin N)) (m0 : Fin N) (hm0 : m0 ∈ S)
    (hmin : ∀ y ∈ S, m0 ≤ y) (hfix : ∀ y ∉ S, σ y = y) :
    IsCycleUpDown σ ↔ altB true ((orb σ m0).map Fin.val) = true ∧ IsCycleUpDown (rest σ m0) := by
  rw [alt_orb_iff]
  constructor
  · intro h
    refine ⟨h m0 (fun k => hmin _ (pow_S hfix k m0 hm0)), fun x hx i hi => ?_⟩
    by_cases hxo : x ∈ orb σ m0
    · rw [rest_period_mem σ m0 x hxo] at hi
      omega
    · have hp := fun k => (pow_notMem σ m0 x hxo k).2
      rw [rest_period_notMem σ m0 x hxo] at hi
      simp only [hp] at hx ⊢
      exact h x hx i hi
  · rintro ⟨h1, h2⟩ x hx i hi
    by_cases hxo : x ∈ orb σ m0
    · obtain ⟨k, hk⟩ := back_to σ m0 x hxo
      have hle := hx k
      rw [hk] at hle
      have hxS : x ∈ S := by
        obtain ⟨n, rfl⟩ := (mem_orb σ m0 x).1 hxo
        exact pow_S hfix n m0 hm0
      have := hmin x hxS
      have hxe : x = m0 := le_antisymm hle this
      subst hxe
      exact h1 i hi
    · have hp := fun k => (pow_notMem σ m0 x hxo k).2
      have := h2 x (by simpa only [hp] using hx) i (by rwa [rest_period_notMem σ m0 x hxo])
      simpa only [hp] using this


def Good {N : ℕ} (S : Finset (Fin N)) (σ : Perm (Fin N)) : Prop :=
  (∀ y ∉ S, σ y = y) ∧ (∀ y ∈ S, σ y ≠ y) ∧ IsCycleUpDown σ

open Classical in
noncomputable def Cnt {N : ℕ} (S : Finset (Fin N)) : ℕ := (Finset.univ.filter (Good S)).card

noncomputable def PF {N : ℕ} (T : Finset (Fin N)) : Finset (List (Fin N)) :=
  T.toList.permutations.toFinset

lemma memPF {N : ℕ} {T : Finset (Fin N)} {l : List (Fin N)} :
    l ∈ PF T ↔ l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ T := by
  unfold PF
  rw [List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    refine ⟨h.nodup_iff.2 T.nodup_toList, fun x => ?_⟩
    rw [h.mem_iff, Finset.mem_toList]
  · rintro ⟨hl, hx⟩
    exact (List.perm_ext_iff_of_nodup hl T.nodup_toList).2 (fun x => by rw [hx, Finset.mem_toList])

noncomputable def Tset {N : ℕ} (σ : Perm (Fin N)) (m0 : Fin N) : Finset (Fin N) :=
  (orb σ m0).tail.toFinset

lemma orb_cons {N : ℕ} (σ : Perm (Fin N)) (m0 : Fin N) : orb σ m0 = m0 :: (orb σ m0).tail := by
  have h := per_pos σ m0
  rw [← orb_length] at h
  obtain ⟨a, t, ht⟩ := List.exists_cons_of_length_pos h
  have h0 := orb_zero σ m0 h
  simp only [ht, List.getElem_cons_zero] at h0
  rw [ht, h0, List.tail_cons]

lemma formPerm_ne {N : ℕ} {l : List (Fin N)} (hl : l.Nodup) (h2 : 2 ≤ l.length) {y : Fin N}
    (hy : y ∈ l) : l.formPerm y ≠ y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  rw [List.formPerm_apply_getElem _ hl]
  intro h
  rw [hl.getElem_inj_iff] at h
  rcases Nat.lt_or_ge (i + 1) l.length with h' | h'
  · rw [Nat.mod_eq_of_lt h'] at h; omega
  · have : i + 1 = l.length := by omega
    rw [this, Nat.mod_self] at h
    omega

open Classical in
lemma fiber {N : ℕ} {S : Finset (Fin N)} {m0 : Fin N} (hm0 : m0 ∈ S)
    (hmin : ∀ y ∈ S, m0 ≤ y) {T : Finset (Fin N)} (hT : T ⊆ S.erase m0) (hne : T.Nonempty) :
    (Finset.univ.filter (fun σ => Good S σ ∧ Tset σ m0 = T)).card =
      ((PF T).filter (fun c => altB false (c.map Fin.val) = true)).card *
        Cnt (S.erase m0 \ T) := by
  unfold Cnt
  rw [← Finset.card_product]
  have hm0T : m0 ∉ T := fun h => by simpa using hT h
  apply Finset.card_nbij' (fun σ => ((orb σ m0).tail, rest σ m0))
    (fun p => (m0 :: p.1).formPerm * p.2)
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ
    obtain ⟨⟨hfix, hder, hud⟩, hT'⟩ := hσ
    have ho := orb_cons σ m0
    have hnd := orb_nodup σ m0
    rw [ho] at hnd
    have hmemo : ∀ y, y ∈ orb σ m0 ↔ y = m0 ∨ y ∈ T := by
      intro y
      rw [ho, List.mem_cons, ← hT', Tset, List.mem_toFinset]
    have hsplit := (UD_split σ S m0 hm0 hmin hfix).1 hud
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [memPF]
      refine ⟨(List.nodup_cons.1 hnd).2, fun x => ?_⟩
      rw [← hT', Tset, List.mem_toFinset]
    · have h1 := hsplit.1
      rw [ho] at h1
      cases ht : (orb σ m0).tail with
      | nil => rfl
      | cons a t =>
        rw [ht] at h1
        simp only [List.map_cons, altB, Bool.and_eq_true] at h1
        simpa using h1.2
    · intro y hy
      by_cases hyo : y ∈ orb σ m0
      · exact rest_mem σ m0 y hyo
      · rw [rest_notMem σ m0 y hyo]
        apply hfix
        intro hyS
        apply hy
        rw [Finset.mem_sdiff, Finset.mem_erase]
        rw [hmemo] at hyo
        push Not at hyo
        exact ⟨⟨hyo.1, hyS⟩, hyo.2⟩
    · intro y hy
      rw [Finset.mem_sdiff, Finset.mem_erase] at hy
      have hyo : y ∉ orb σ m0 := by
        rw [hmemo]; push Not; exact ⟨hy.1.1, hy.2⟩
      rw [rest_notMem σ m0 y hyo]
      exact hder y hy.1.2
    · exact hsplit.2
  · rintro ⟨c, τ⟩ hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hp
    obtain ⟨⟨hc, hca⟩, hτfix, hτder, hτud⟩ := hp
    rw [memPF] at hc
    have hl : (m0 :: c).Nodup := List.nodup_cons.2 ⟨fun h => hm0T ((hc.2 m0).1 h), hc.1⟩
    have hcne : c ≠ [] := by
      obtain ⟨t, ht⟩ := hne
      intro h
      have := (hc.2 t).2 ht
      simp [h] at this
    have h2 : 2 ≤ (m0 :: c).length := by
      cases c with
      | nil => exact absurd rfl hcne
      | cons a t => simp
    have h0 : 0 < (m0 :: c).length := by simp
    have hτl : ∀ y ∈ m0 :: c, τ y = y := by
      intro y hy
      apply hτfix
      rw [Finset.mem_sdiff, Finset.mem_erase]
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact fun h => h.1.1 rfl
      · exact fun h => h.2 ((hc.2 y).1 hy)
    have horb := glue_orb (m0 :: c) hl h0 τ hτl
    have hrest := rest_glue (m0 :: c) hl h0 τ hτl
    simp only [List.getElem_cons_zero] at horb hrest
    set σ := (m0 :: c).formPerm * τ with hσ
    have hlS : ∀ y ∈ m0 :: c, y ∈ S := by
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hm0
      · exact (Finset.mem_erase.1 (hT ((hc.2 y).1 hy))).2
    have hfix : ∀ y ∉ S, σ y = y := by
      intro y hy
      rw [hσ, Perm.mul_apply, hτfix y (fun h => hy (Finset.mem_erase.1
        (Finset.mem_sdiff.1 h).1).2), List.formPerm_apply_of_notMem (fun h => hy (hlS y h))]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨⟨hfix, ?_, ?_⟩, ?_⟩
    · intro y hy
      by_cases hyl : y ∈ m0 :: c
      · rw [Perm.mul_apply, hτl y hyl]
        exact formPerm_ne hl h2 hyl
      · have hyR : y ∈ S.erase m0 \ T := by
          rw [Finset.mem_sdiff, Finset.mem_erase]
          simp only [List.mem_cons, not_or] at hyl
          exact ⟨⟨hyl.1, hy⟩, fun h => hyl.2 ((hc.2 y).2 h)⟩
        have hτy := maps_S hτfix y hyR
        have hτyl : τ y ∉ m0 :: c := by
          intro h
          have e := τ.injective (hτl _ h)
          rw [e] at h
          exact hyl h
        rw [Perm.mul_apply, List.formPerm_apply_of_notMem hτyl]
        exact hτder y hyR
    · rw [UD_split σ S m0 hm0 hmin hfix, horb, hrest]
      refine ⟨?_, hτud⟩
      cases c with
      | nil => exact absurd rfl hcne
      | cons a t =>
        simp only [List.map_cons, altB, Bool.and_eq_true]
        refine ⟨?_, by simpa using hca⟩
        have haT := (hc.2 a).1 (by simp)
        have := Finset.mem_erase.1 (hT haT)
        have hle := hmin a this.2
        have : m0 < a := lt_of_le_of_ne hle (Ne.symm this.1)
        simpa using (Fin.lt_def.1 this)
    · rw [Tset, horb, List.tail_cons]
      ext x
      rw [List.mem_toFinset, hc.2]
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ
    show (m0 :: (orb σ m0).tail).formPerm * rest σ m0 = σ
    rw [← orb_cons, glue_rest]
  · rintro ⟨c, τ⟩ hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hp
    obtain ⟨⟨hc, -⟩, hτfix, -, -⟩ := hp
    rw [memPF] at hc
    have hl : (m0 :: c).Nodup := List.nodup_cons.2 ⟨fun h => hm0T ((hc.2 m0).1 h), hc.1⟩
    have h0 : 0 < (m0 :: c).length := by simp
    have hτl : ∀ y ∈ m0 :: c, τ y = y := by
      intro y hy
      apply hτfix
      rw [Finset.mem_sdiff, Finset.mem_erase]
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact fun h => h.1.1 rfl
      · exact fun h => h.2 ((hc.2 y).1 hy)
    have horb := glue_orb (m0 :: c) hl h0 τ hτl
    have hrest := rest_glue (m0 :: c) hl h0 τ hτl
    simp only [List.getElem_cons_zero] at horb hrest
    show ((orb ((m0 :: c).formPerm * τ) m0).tail, rest ((m0 :: c).formPerm * τ) m0) = (c, τ)
    rw [horb, hrest, List.tail_cons]



lemma val_filterMap {N : ℕ} : ∀ (l : List (Fin N)),
    (l.map Fin.val).filterMap (fun x => if h : x < N then some (⟨x, h⟩ : Fin N) else none) = l
  | [] => rfl
  | a :: t => by simp [val_filterMap t]

lemma filterMap_val {N : ℕ} : ∀ (l : List ℕ), (∀ x ∈ l, x < N) →
    (l.filterMap (fun x => if h : x < N then some (⟨x, h⟩ : Fin N) else none)).map Fin.val = l
  | [], _ => rfl
  | a :: t, h => by
    have ha := h a (by simp)
    simp [ha, filterMap_val t (fun x hx => h x (by simp [hx]))]

lemma PF_U {N : ℕ} (T : Finset (Fin N)) :
    ((PF T).filter (fun c => altB false (c.map Fin.val) = true)).card =
      U false (T.map Fin.valEmbedding) := by
  unfold U
  apply Finset.card_nbij' (fun c => c.map Fin.val)
    (fun l => l.filterMap (fun x => if h : x < N then some (⟨x, h⟩ : Fin N) else none))
  · intro c hc
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc ⊢
    refine ⟨?_, hc.2⟩
    rw [memPF] at hc
    rw [memP]
    refine ⟨hc.1.1.map Fin.val_injective, fun x => ?_⟩
    simp only [List.mem_map, Finset.mem_map, Fin.valEmbedding_apply, hc.1.2]
  · intro l hl
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl ⊢
    rw [memP] at hl
    have hlt : ∀ x ∈ l, x < N := by
      intro x hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 ((hl.1.2 x).1 hx)
      exact y.is_lt
    rw [filterMap_val l hlt]
    refine ⟨?_, hl.2⟩
    rw [memPF]
    have hm := filterMap_val l hlt
    constructor
    · rw [← hm] at hl
      exact List.Nodup.of_map _ hl.1.1
    · intro x
      have := hl.1.2 x.val
      rw [← hm] at this
      simp only [List.mem_map, Finset.mem_map, Fin.valEmbedding_apply] at this
      constructor
      · intro hx
        obtain ⟨y, hy, hyx⟩ := this.1 ⟨x, hx, rfl⟩
        rwa [Fin.val_injective hyx] at hy
      · intro hx
        obtain ⟨y, hy, hyx⟩ := this.2 ⟨x, hx, rfl⟩
        rwa [Fin.val_injective hyx] at hy
  · intro c _
    exact val_filterMap c
  · intro l hl
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl
    rw [memP] at hl
    apply filterMap_val
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 ((hl.1.2 x).1 hx)
    exact y.is_lt

open Classical in
lemma C_rec {N : ℕ} (S : Finset (Fin N)) (hS : S.Nonempty) :
    Cnt S = ∑ T ∈ (S.erase (S.min' hS)).powerset,
      (if T.Nonempty then U false (T.map Fin.valEmbedding) * Cnt (S.erase (S.min' hS) \ T)
        else 0) := by
  set m0 := S.min' hS with hm0def
  have hm0 : m0 ∈ S := S.min'_mem hS
  have hmin : ∀ y ∈ S, m0 ≤ y := fun y hy => S.min'_le y hy
  have hmaps : Set.MapsTo (fun σ => Tset σ m0) ↑(Finset.univ.filter (Good S))
      ↑((S.erase m0).powerset) := by
    intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
    intro y hy
    rw [Tset, List.mem_toFinset] at hy
    have hnd := orb_nodup σ m0
    rw [orb_cons] at hnd
    rw [Finset.mem_erase]
    refine ⟨fun h => (List.nodup_cons.1 hnd).1 (h ▸ hy), ?_⟩
    have hyo : y ∈ orb σ m0 := by rw [orb_cons]; exact List.mem_cons_of_mem _ hy
    obtain ⟨n, rfl⟩ := (mem_orb σ m0 y).1 hyo
    exact pow_S hσ.1 n m0 hm0
  unfold Cnt
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.filter_filter]
  split_ifs with hne
  · rw [fiber hm0 hmin (Finset.mem_powerset.1 hT) hne, PF_U]
    rfl
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro σ - ⟨hg, hTs⟩
    apply hne
    rw [← hTs]
    have hσm := hg.2.1 m0 hm0
    have hlen : 2 ≤ (orb σ m0).length := by
      rw [orb_length]
      have hp := per_pos σ m0
      by_contra h
      have h1 : minimalPeriod σ m0 = 1 := by omega
      rw [minimalPeriod_eq_one_iff_isFixedPt] at h1
      exact hσm h1
    rw [orb_cons] at hlen
    cases ht : (orb σ m0).tail with
    | nil => rw [ht] at hlen; simp at hlen
    | cons a t => exact ⟨a, by rw [Tset, ht]; simp⟩

open Classical in
lemma C_empty (N : ℕ) : Cnt (∅ : Finset (Fin N)) = 1 := by
  unfold Cnt
  rw [Finset.card_eq_one]
  refine ⟨1, ?_⟩
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hfix, -, -⟩
    ext y
    simp [hfix y (Finset.notMem_empty y)]
  · rintro rfl
    refine ⟨fun y _ => rfl, fun y hy => absurd hy (Finset.notMem_empty y), ?_⟩
    intro x _ i hi
    have : minimalPeriod (⇑(1 : Perm (Fin N))) x = 1 := by
      rw [minimalPeriod_eq_one_iff_isFixedPt]; rfl
    rw [this] at hi
    omega

lemma C_invariant : ∀ (n : ℕ) {N N' : ℕ} (S : Finset (Fin N)) (S' : Finset (Fin N')),
    S.card = n → S'.card = n → Cnt S = Cnt S' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N N' S S' hS hS'
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Finset.card_eq_zero] at hS hS'
      subst hS hS'
      rw [C_empty, C_empty]
    · have hne : S.Nonempty := Finset.card_pos.1 (by omega)
      have hne' : S'.Nonempty := Finset.card_pos.1 (by omega)
      have key : ∀ {M : ℕ} (W : Finset (Fin M)) (hW : W.Nonempty), W.card = n →
          Cnt W = ∑ k ∈ Finset.range (n - 1 + 1), (n - 1).choose k •
            (if k ≠ 0 then alt k * Cnt (Finset.univ : Finset (Fin (n - 1 - k))) else 0) := by
        intro M W hW hWc
        rw [C_rec W hW]
        have hcard : (W.erase (W.min' hW)).card = n - 1 := by
          rw [Finset.card_erase_of_mem (W.min'_mem hW), hWc]
        rw [← hcard, ← Finset.sum_powerset_apply_card (fun k =>
          if k ≠ 0 then alt k * Cnt (Finset.univ : Finset (Fin ((W.erase (W.min' hW)).card - k)))
            else 0)]
        apply Finset.sum_congr rfl
        intro T hT
        have hTs := Finset.mem_powerset.1 hT
        have hc2 : (W.erase (W.min' hW) \ T).card = (W.erase (W.min' hW)).card - T.card :=
          Finset.card_sdiff_of_subset hTs
        by_cases hTe : T.Nonempty
        · have hT0 : T.card ≠ 0 := (Finset.card_pos.2 hTe).ne'
          rw [if_pos hTe, if_pos hT0, U_eq_alt, Finset.card_map]
          congr 1
          exact ih ((W.erase (W.min' hW)).card - T.card)
            (by have := Finset.card_le_card hTs; omega) _ _ hc2
            (by rw [Finset.card_univ, Fintype.card_fin])
        · have hT0 : T.card = 0 := by
            rw [Finset.card_eq_zero]; exact Finset.not_nonempty_iff_eq_empty.1 hTe
          rw [if_neg hTe, if_neg (not_not.2 hT0)]
      rw [key S hne hS, key S' hne' hS']

lemma count_C (n : ℕ) : count n = Cnt (Finset.univ : Finset (Fin n)) := by
  classical
  rw [count, Cnt, ← Fintype.card_subtype, Nat.card_eq_fintype_card]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro σ
  simp [Good]


lemma U_empty (b : Bool) : U b ∅ = 1 := by
  unfold U
  rw [Finset.card_eq_one]
  refine ⟨[], ?_⟩
  ext l
  simp only [Finset.mem_filter, Finset.mem_singleton, memP, Finset.notMem_empty, iff_false]
  constructor
  · rintro ⟨⟨-, h⟩, -⟩
    cases l with
    | nil => rfl
    | cons a t => exact absurd (List.mem_cons_self) (h a)
  · rintro rfl
    simp [altB]

lemma alt_zero : alt 0 = 1 := U_empty false

lemma alt_one : alt 1 = 1 := by
  unfold alt
  rw [show Finset.range 1 = {0} by rfl, U_single]

lemma count_zero : count 0 = 1 := by
  rw [count, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨1, fun x => x.elim0, fun x => x.elim0⟩⟩⟩

end Comb

section CombRec

open Equiv Function

lemma count_rec (n : ℕ) :
    count (n + 1) = ∑ m ∈ Finset.range (n + 1),
      n.choose m * (if m = 0 then 0 else alt m) * count (n - m) := by
  rw [count_C, C_rec _ Finset.univ_nonempty]
  have hcard : ((Finset.univ : Finset (Fin (n + 1))).erase
      ((Finset.univ : Finset (Fin (n + 1))).min' Finset.univ_nonempty)).card = n := by
    rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), Finset.card_univ, Fintype.card_fin]
    rfl
  set W := (Finset.univ : Finset (Fin (n + 1))).erase
      ((Finset.univ : Finset (Fin (n + 1))).min' Finset.univ_nonempty) with hW
  have hsum := Finset.sum_powerset_apply_card
    (fun k => (if k = 0 then 0 else alt k) * count (n - k)) (x := W)
  rw [hcard] at hsum
  have hR : ∑ m ∈ Finset.range (n + 1),
      n.choose m * (if m = 0 then 0 else alt m) * count (n - m) =
      ∑ m ∈ Finset.range (n + 1),
        n.choose m • ((if m = 0 then 0 else alt m) * count (n - m)) := by
    apply Finset.sum_congr rfl
    intro m _
    rw [smul_eq_mul, mul_assoc]
  rw [hR, ← hsum]
  apply Finset.sum_congr rfl
  intro T hT
  have hTs := Finset.mem_powerset.1 hT
  have hc2 : (W \ T).card = n - T.card := by rw [Finset.card_sdiff_of_subset hTs, hcard]
  by_cases hTe : T.Nonempty
  · have hT0 : T.card ≠ 0 := (Finset.card_pos.2 hTe).ne'
    rw [if_pos hTe, if_neg hT0, U_eq_alt, Finset.card_map, count_C]
    congr 1
    apply C_invariant (n - T.card) _ _ hc2
    rw [Finset.card_univ, Fintype.card_fin]
  · have hT0 : T.card = 0 := by
      rw [Finset.card_eq_zero]; exact Finset.not_nonempty_iff_eq_empty.1 hTe
    rw [if_neg hTe, if_pos hT0, zero_mul]

end CombRec

lemma count_eq (n : ℕ) : (count n : ℚ) = coeff n ogf := by
  apply coeff_ogf_of_rec (fun m => (alt m : ℚ)) (fun n => (count n : ℚ))
  · simp [alt_zero]
  · simp [alt_one]
  · intro m hm
    exact_mod_cast alt_andre m hm
  · simp [count_zero]
  · intro n
    rw [count_rec n]
    push_cast
    apply Finset.sum_congr rfl
    intro m hm
    by_cases h : m = 0 <;> simp [shifted, h]

end A186364Pf

open A186364Pf OMA.S_oeis_a186364_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a186364_c2.main := by
  refine ⟨count_eq, tails, ?_, fun k => ⟨by simp [tails], ?_⟩⟩
  · simp [tails, linearTerm, jacobi, previous, normalized, ogf, basis]
  · rw [← twice_quadraticHalf k]
    simp only [tails]
    linear_combination (2 * linearTerm (k + 1) * linearTerm k) * jacobi_eq k
