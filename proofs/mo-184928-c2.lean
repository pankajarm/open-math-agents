import OMAStatements.S_mo_184928_c2

/-!
# Proof of `mo-184928-c2`

Credit: @pankajarm.

Proves all four conjuncts of `OMA.S_mo_184928_c2.main`:
- Passing to `ℂ[z, w]` via the isomorphism `z = x + i y`, `w = x - i y` sends `x^2 + y^2` to
  `z w`, `Re[(x + i y)^n]` to `(z^n + w^n) / 2`, and `Im[(x + i y)^n]` to `(z^n - w^n) / (2 i)`.
- Rotation invariance by `2π/n` restricts the support of the transformed polynomial `F ∈ ℂ[z, w]`
  to monomials `z^a w^b` with `n ∣ (a - b)`; reflection `(x, y) ↦ (x, -y)` acts by swapping `z`
  and `w`, while reality forces `conj (F_{a,b}) = F_{b,a}`.
- Symmetrizing `2 F = F ± swap F` and applying the Chebyshev recurrences for `z^{kn} + w^{kn}`
  and `(z^{kn} - w^{kn}) / (z^n - w^n)` yields the existence of `Q ∈ ℝ[u, v]` in both the
  invariant and anti-invariant cases for every `n ≥ 1`.
- Algebraic independence of `x^2 + y^2` and `Re[(x + i y)^n]` (via the maximum-weight monomial in
  `ℂ[z, w]`) together with `imPow n ≠ 0` gives uniqueness of `Q` in both cases.
-/

open MvPolynomial OMA.S_mo_184928_c2

private abbrev R2 := MvPolynomial (Fin 2) ℝ
private abbrev C2 := MvPolynomial (Fin 2) ℂ

private noncomputable def toC : R2 →+* C2 :=
  MvPolynomial.map (algebraMap ℝ ℂ)

private theorem toC_injective : Function.Injective toC :=
  MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective

private theorem toC_C (r : ℝ) : toC (C r) = C (r : ℂ) := by
  simp [toC]

private theorem toC_X (i : Fin 2) : toC (X i) = X i := by
  simp [toC]

private theorem eval_toC (p : R2) (x y : ℝ) :
    eval ![(x : ℂ), (y : ℂ)] (toC p) = (eval ![x, y] p : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp [toC_C]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, toC_X, eval_X, hp, Complex.ofReal_mul]
    fin_cases i <;> rfl

private theorem aeval_C_eq {R : Type*} [CommSemiring R] (f : Fin 2 → MvPolynomial (Fin 2) R)
    (c : R) : aeval f (C c) = C c := by
  rw [aeval_C, MvPolynomial.algebraMap_eq]

private theorem eval_eq_aeval_self {R : Type*} [CommSemiring R] (v : Fin 2 → R)
    (p : MvPolynomial (Fin 2) R) : eval v p = aeval v p := by
  rfl

private noncomputable def Φ : C2 →ₐ[ℂ] C2 :=
  aeval ![C (1 / 2 : ℂ) * (X 0 + X 1), C (-Complex.I / 2) * (X 0 - X 1)]

private noncomputable def Ψ : C2 →ₐ[ℂ] C2 :=
  aeval ![X 0 + C Complex.I * X 1, X 0 - C Complex.I * X 1]

private theorem Φ_C (c : ℂ) : Φ (C c) = C c := aeval_C_eq _ c
private theorem Ψ_C (c : ℂ) : Ψ (C c) = C c := aeval_C_eq _ c

private theorem Φ_X0 : Φ (X 0) = C (1 / 2 : ℂ) * (X 0 + X 1) := by simp [Φ]
private theorem Φ_X1 : Φ (X 1) = C (-Complex.I / 2) * (X 0 - X 1) := by simp [Φ]
private theorem Ψ_X0 : Ψ (X 0) = X 0 + C Complex.I * X 1 := by simp [Ψ]
private theorem Ψ_X1 : Ψ (X 1) = X 0 - C Complex.I * X 1 := by simp [Ψ]

private theorem Ψ_Φ (F : C2) : Ψ (Φ F) = F := by
  have hcomp : Ψ.comp Φ = AlgHom.id ℂ C2 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change Ψ (Φ (X 0)) = X 0
      simp only [Φ_X0, map_mul, map_add, Ψ_C, Ψ_X0, Ψ_X1]
      have h : (C (1 / 2 : ℂ) : C2) * (X 0 + C Complex.I * X 1 + (X 0 - C Complex.I * X 1)) =
          C ((1 / 2 : ℂ) * 2) * X 0 := by
        rw [map_mul, map_ofNat]
        ring
      rw [h]
      norm_num
    · change Ψ (Φ (X 1)) = X 1
      simp only [Φ_X1, map_mul, map_sub, Ψ_C, Ψ_X0, Ψ_X1]
      have hsub : (X 0 + C Complex.I * X 1 : C2) - (X 0 - C Complex.I * X 1) =
          C (2 * Complex.I) * X 1 := by
        rw [map_mul, map_ofNat]
        ring
      have hscalar : (-Complex.I / 2 : ℂ) * (2 * Complex.I) = 1 := by
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hsub, ← mul_assoc, ← map_mul, hscalar, map_one, one_mul]
  exact AlgHom.congr_fun hcomp F

private theorem Φ_Ψ (F : C2) : Φ (Ψ F) = F := by
  have hcomp : Φ.comp Ψ = AlgHom.id ℂ C2 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change Φ (Ψ (X 0)) = X 0
      simp only [Ψ_X0, map_add, map_mul, Φ_C, Φ_X0, Φ_X1]
      have h1 : Complex.I * (-Complex.I / 2 : ℂ) = 1 / 2 := by
        ring_nf
        rw [Complex.I_sq]
        ring
      calc
        (C (1 / 2 : ℂ) : C2) * (X 0 + X 1) + C Complex.I * (C (-Complex.I / 2) * (X 0 - X 1))
            = C (1 / 2 : ℂ) * (X 0 + X 1) + C (Complex.I * (-Complex.I / 2)) * (X 0 - X 1) := by
              rw [← mul_assoc, ← map_mul]
        _ = C (1 / 2 : ℂ) * (X 0 + X 1) + C (1 / 2 : ℂ) * (X 0 - X 1) := by rw [h1]
        _ = C (1 / 2 + 1 / 2 : ℂ) * X 0 := by rw [map_add]; ring
        _ = X 0 := by norm_num
    · change Φ (Ψ (X 1)) = X 1
      simp only [Ψ_X1, map_sub, map_mul, Φ_C, Φ_X0, Φ_X1]
      have h1 : Complex.I * (-Complex.I / 2 : ℂ) = 1 / 2 := by
        ring_nf
        rw [Complex.I_sq]
        ring
      calc
        (C (1 / 2 : ℂ) : C2) * (X 0 + X 1) - C Complex.I * (C (-Complex.I / 2) * (X 0 - X 1))
            = C (1 / 2 : ℂ) * (X 0 + X 1) - C (Complex.I * (-Complex.I / 2)) * (X 0 - X 1) := by
              rw [← mul_assoc, ← map_mul]
        _ = C (1 / 2 : ℂ) * (X 0 + X 1) - C (1 / 2 : ℂ) * (X 0 - X 1) := by rw [h1]
        _ = C (1 / 2 + 1 / 2 : ℂ) * X 1 := by rw [map_add]; ring
        _ = X 1 := by norm_num
  exact AlgHom.congr_fun hcomp F

private theorem Φ_injective : Function.Injective Φ :=
  Function.LeftInverse.injective Ψ_Φ

private theorem eval_Φ (F : C2) (z w : ℂ) :
    eval ![z, w] (Φ F) = eval ![(z + w) / 2, -Complex.I / 2 * (z - w)] F := by
  have hcomp :
      (aeval ![z, w]).comp Φ = aeval ![(z + w) / 2, -Complex.I / 2 * (z - w)] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [Φ_X0]; ring
    · simp [Φ_X1]
  exact AlgHom.congr_fun hcomp F

private theorem eval_Ψ (F : C2) (x y : ℂ) :
    eval ![x, y] (Ψ F) = eval ![x + Complex.I * y, x - Complex.I * y] F := by
  have hcomp :
      (aeval ![x, y]).comp Ψ = aeval ![x + Complex.I * y, x - Complex.I * y] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [Ψ_X0]
    · simp [Ψ_X1]
  exact AlgHom.congr_fun hcomp F

private theorem eval_Φ_toC (p : R2) (x y : ℝ) :
    eval ![(x : ℂ) + Complex.I * (y : ℂ), (x : ℂ) - Complex.I * (y : ℂ)] (Φ (toC p)) =
      (eval ![x, y] p : ℂ) := by
  rw [eval_Φ]
  have h1 : (((x : ℂ) + Complex.I * (y : ℂ)) + ((x : ℂ) - Complex.I * (y : ℂ))) / 2 = (x : ℂ) := by
    ring
  have h2 :
      -Complex.I / 2 * (((x : ℂ) + Complex.I * (y : ℂ)) - ((x : ℂ) - Complex.I * (y : ℂ))) =
        (y : ℂ) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [h1, h2, eval_toC]

private theorem I_pow_even {k : ℕ} (hk : Even k) :
    Complex.I ^ k = ((-1 : ℂ) ^ (k / 2)) := by
  obtain ⟨m, rfl⟩ := hk
  have hm : (m + m) / 2 = m := by omega
  rw [hm, ← two_mul, pow_mul, Complex.I_sq]

private theorem I_pow_odd {k : ℕ} (hk : Odd k) :
    Complex.I ^ k = ((-1 : ℂ) ^ (k / 2)) * Complex.I := by
  obtain ⟨m, rfl⟩ := hk
  have hm : (2 * m + 1) / 2 = m := by omega
  rw [hm, pow_succ, pow_mul, Complex.I_sq]

private theorem neg_I_pow_even {k : ℕ} (hk : Even k) :
    (-Complex.I) ^ k = ((-1 : ℂ) ^ (k / 2)) := by
  rw [neg_eq_neg_one_mul, mul_pow, hk.neg_one_pow, one_mul, I_pow_even hk]

private theorem neg_I_pow_odd {k : ℕ} (hk : Odd k) :
    (-Complex.I) ^ k = -(((-1 : ℂ) ^ (k / 2)) * Complex.I) := by
  rw [neg_eq_neg_one_mul, mul_pow, hk.neg_one_pow, neg_one_mul, I_pow_odd hk]

private theorem add_I_pow (n : ℕ) :
    (X 0 + C Complex.I * X 1 : C2) ^ n = toC (rePow n) + C Complex.I * toC (imPow n) := by
  rw [add_comm, add_pow]
  simp only [rePow, imPow, map_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.even_or_odd k with he | ho
  · have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr he
    simp only [he, hno, ↓reduceIte, map_zero, mul_zero, add_zero, map_mul, map_pow, toC_C, toC_X]
    rw [mul_pow, ← map_pow, I_pow_even he]
    push_cast
    rw [map_pow, map_natCast, map_neg, map_one]
    ring
  · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr ho
    simp only [ho, hne, ↓reduceIte, map_zero, zero_add, map_mul, map_pow, toC_C, toC_X]
    rw [mul_pow, ← map_pow, I_pow_odd ho, map_mul]
    push_cast
    rw [map_pow, map_natCast, map_neg, map_one]
    ring

private theorem sub_I_pow (n : ℕ) :
    (X 0 - C Complex.I * X 1 : C2) ^ n = toC (rePow n) - C Complex.I * toC (imPow n) := by
  rw [sub_eq_add_neg, add_comm, add_pow, sub_eq_add_neg]
  simp only [rePow, imPow, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hneg : -(C Complex.I * X 1 : C2) = C (-Complex.I) * X 1 := by
    rw [map_neg]; ring
  rw [hneg]
  rcases Nat.even_or_odd k with he | ho
  · have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr he
    simp only [he, hno, ↓reduceIte, map_zero, mul_zero, neg_zero, add_zero, map_mul, map_pow,
      toC_C, toC_X]
    rw [mul_pow, ← map_pow, neg_I_pow_even he]
    push_cast
    rw [map_pow, map_natCast, map_neg, map_one]
    ring
  · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr ho
    simp only [ho, hne, ↓reduceIte, map_zero, zero_add, map_mul, map_pow, toC_C, toC_X]
    rw [mul_pow, ← map_pow, neg_I_pow_odd ho, map_neg, map_mul]
    push_cast
    rw [map_pow, map_natCast, map_neg, map_one]
    ring

private theorem Φ_toC_rSq : Φ (toC rSq) = X 0 * X 1 := by
  have h1 : toC rSq = (X 0 + C Complex.I * X 1 : C2) * (X 0 - C Complex.I * X 1) := by
    simp only [rSq, map_add, map_pow, toC_X]
    have hI2 : (C Complex.I : C2) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    calc
      (X 0 : C2) ^ 2 + X 1 ^ 2 = X 0 ^ 2 - (C Complex.I) ^ 2 * X 1 ^ 2 := by rw [hI2]; ring
      _ = (X 0 + C Complex.I * X 1) * (X 0 - C Complex.I * X 1) := by ring
  have hX0 : Φ (X 0 + C Complex.I * X 1) = X 0 := by
    rw [← Ψ_X0, Φ_Ψ]
  have hX1 : Φ (X 0 - C Complex.I * X 1) = X 1 := by
    rw [← Ψ_X1, Φ_Ψ]
  rw [h1, map_mul, hX0, hX1]

private theorem Φ_toC_rePow (n : ℕ) :
    Φ (toC (rePow n)) = C (1 / 2 : ℂ) * (X 0 ^ n + X 1 ^ n) := by
  have hX0 : Φ (X 0 + C Complex.I * X 1) = X 0 := by rw [← Ψ_X0, Φ_Ψ]
  have hX1 : Φ (X 0 - C Complex.I * X 1) = X 1 := by rw [← Ψ_X1, Φ_Ψ]
  have hadd := congrArg Φ (add_I_pow n)
  have hsub := congrArg Φ (sub_I_pow n)
  simp only [map_pow, map_add, map_sub, map_mul, Φ_C, hX0, hX1] at hadd hsub
  have h2 : (C (2 : ℂ) : C2) * Φ (toC (rePow n)) = X 0 ^ n + X 1 ^ n := by
    rw [map_ofNat]
    linear_combination -hadd - hsub
  have hhalf : (C (1 / 2 : ℂ) : C2) * C (2 : ℂ) = 1 := by
    rw [← map_mul]; norm_num
  calc
    Φ (toC (rePow n)) = (C (1 / 2 : ℂ) * C (2 : ℂ)) * Φ (toC (rePow n)) := by rw [hhalf, one_mul]
    _ = C (1 / 2 : ℂ) * (C (2 : ℂ) * Φ (toC (rePow n))) := by ring
    _ = C (1 / 2 : ℂ) * (X 0 ^ n + X 1 ^ n) := by rw [h2]

private theorem Φ_toC_imPow (n : ℕ) :
    Φ (toC (imPow n)) = C (-Complex.I / 2) * (X 0 ^ n - X 1 ^ n) := by
  have hX0 : Φ (X 0 + C Complex.I * X 1) = X 0 := by rw [← Ψ_X0, Φ_Ψ]
  have hX1 : Φ (X 0 - C Complex.I * X 1) = X 1 := by rw [← Ψ_X1, Φ_Ψ]
  have hadd := congrArg Φ (add_I_pow n)
  have hsub := congrArg Φ (sub_I_pow n)
  simp only [map_pow, map_add, map_sub, map_mul, Φ_C, hX0, hX1] at hadd hsub
  have h2 : (C (2 * Complex.I : ℂ) : C2) * Φ (toC (imPow n)) = X 0 ^ n - X 1 ^ n := by
    rw [map_mul, map_ofNat]
    linear_combination -hadd + hsub
  have hinv : (C (-Complex.I / 2 : ℂ) : C2) * C (2 * Complex.I : ℂ) = 1 := by
    rw [← map_mul]
    have : (-Complex.I / 2 : ℂ) * (2 * Complex.I) = 1 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [this, map_one]
  calc
    Φ (toC (imPow n)) = (C (-Complex.I / 2) * C (2 * Complex.I)) * Φ (toC (imPow n)) := by
      rw [hinv, one_mul]
    _ = C (-Complex.I / 2) * (C (2 * Complex.I) * Φ (toC (imPow n))) := by ring
    _ = C (-Complex.I / 2) * (X 0 ^ n - X 1 ^ n) := by rw [h2]

private theorem eval_re_im_pow (n : ℕ) (x y : ℝ) :
    ((x : ℂ) + Complex.I * (y : ℂ)) ^ n =
      (eval ![x, y] (rePow n) : ℂ) + Complex.I * (eval ![x, y] (imPow n) : ℂ) := by
  have h := congrArg (eval ![(x : ℂ), (y : ℂ)]) (add_I_pow n)
  simp only [map_pow, map_add, map_mul, eval_X, eval_C, Matrix.cons_val_zero,
    Matrix.cons_val_one, eval_toC] at h
  exact h

private theorem eval_rePow (n : ℕ) (x y : ℝ) :
    eval ![x, y] (rePow n) = (((x : ℂ) + Complex.I * (y : ℂ)) ^ n).re := by
  have h := congrArg Complex.re (eval_re_im_pow n x y)
  simpa using h.symm

private theorem eval_imPow (n : ℕ) (x y : ℝ) :
    eval ![x, y] (imPow n) = (((x : ℂ) + Complex.I * (y : ℂ)) ^ n).im := by
  have h := congrArg Complex.im (eval_re_im_pow n x y)
  simpa using h.symm

private theorem rot_complex (θ x y : ℝ) :
    (((x * Real.cos θ - y * Real.sin θ : ℝ) : ℂ) +
      Complex.I * ((x * Real.sin θ + y * Real.cos θ : ℝ) : ℂ)) =
      Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + Complex.I * (y : ℂ)) := by
  rw [Complex.exp_mul_I]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem rot_complex_conj (θ x y : ℝ) :
    (((x * Real.cos θ - y * Real.sin θ : ℝ) : ℂ) -
      Complex.I * ((x * Real.sin θ + y * Real.cos θ : ℝ) : ℂ)) =
      (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ * ((x : ℂ) - Complex.I * (y : ℂ)) := by
  rw [← Complex.exp_neg, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem part2 (n : ℕ) (hn : 1 ≤ n) :
    imPow n ≠ 0 ∧ RotInvariant n (imPow n) ∧ OddInY (imPow n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    set θ : ℝ := Real.pi / (2 * (n : ℝ))
    have hev := eval_imPow n (Real.cos θ) (Real.sin θ)
    rw [h0, map_zero] at hev
    have hcx : ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I]
      push_cast
      ring
    rw [hcx, ← Complex.exp_nat_mul] at hev
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (n : ℂ) * ((θ : ℂ) * Complex.I) = (Real.pi / 2 : ℂ) * Complex.I := by
      simp only [θ]
      push_cast
      field_simp [hn0]
    rw [harg, Complex.exp_pi_div_two_mul_I, Complex.I_im] at hev
    norm_num at hev
  · intro x y
    rw [eval_imPow, eval_imPow, rot_complex, mul_pow, ← Complex.exp_nat_mul]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (n : ℂ) * (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I := by
      push_cast
      field_simp [hn0]
    rw [harg, Complex.exp_two_pi_mul_I, one_mul]
  · intro x y
    rw [eval_imPow, eval_imPow]
    have hconj : ((x : ℂ) + Complex.I * ((-y : ℝ) : ℂ)) =
        starRingEnd ℂ ((x : ℂ) + Complex.I * (y : ℂ)) := by
      simp [Complex.conj_ofReal]
    rw [hconj, ← map_pow, Complex.conj_im]

private theorem rot_even_rSq (n : ℕ) : RotInvariant n rSq ∧ EvenInY rSq := by
  constructor
  · intro x y
    simp only [rSq, map_add, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi / (n : ℝ))
    nlinarith
  · intro x y
    simp [rSq]

private theorem rot_even_rePow (n : ℕ) (hn : 1 ≤ n) :
    RotInvariant n (rePow n) ∧ EvenInY (rePow n) := by
  constructor
  · intro x y
    rw [eval_rePow, eval_rePow, rot_complex, mul_pow, ← Complex.exp_nat_mul]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (n : ℂ) * (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I := by
      push_cast
      field_simp [hn0]
    rw [harg, Complex.exp_two_pi_mul_I, one_mul]
  · intro x y
    rw [eval_rePow, eval_rePow]
    have hconj : ((x : ℂ) + Complex.I * ((-y : ℝ) : ℂ)) =
        starRingEnd ℂ ((x : ℂ) + Complex.I * (y : ℂ)) := by
      simp [Complex.conj_ofReal]
    rw [hconj, ← map_pow, Complex.conj_re]

private theorem rot_even_aeval (n : ℕ) (hn : 1 ≤ n) (Q : R2) :
    RotInvariant n (aeval ![rSq, rePow n] Q) ∧ EvenInY (aeval ![rSq, rePow n] Q) := by
  have hre := rot_even_rePow n hn
  have hr := rot_even_rSq n
  have hev_comp : ∀ (a b : ℝ),
      eval ![a, b] (aeval ![rSq, rePow n] Q) =
        eval ![eval ![a, b] rSq, eval ![a, b] (rePow n)] Q := by
    intro a b
    have hcomp :
        (aeval ![a, b]).comp (aeval ![rSq, rePow n]) =
          aeval ![eval ![a, b] rSq, eval ![a, b] (rePow n)] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [aeval_X]
      · simp [aeval_X]
    exact AlgHom.congr_fun hcomp Q
  constructor
  · intro x y
    rw [hev_comp, hev_comp, hr.1 x y, hre.1 x y]
  · intro x y
    rw [hev_comp, hev_comp, hr.2 x y, hre.2 x y]

private theorem eq_zero_of_eval_real (G : C2)
    (hG : ∀ x y : ℝ, eval ![(x : ℂ), (y : ℂ)] G = 0) : G = 0 := by
  let reP : R2 := ∑ m ∈ G.support, monomial m (G.coeff m).re
  let imP : R2 := ∑ m ∈ G.support, monomial m (G.coeff m).im
  have hdecomp : ∀ x y : ℝ,
      eval ![(x : ℂ), (y : ℂ)] G =
        (eval ![x, y] reP : ℂ) + Complex.I * (eval ![x, y] imP : ℂ) := by
    intro x y
    conv_lhs => rw [G.as_sum]
    simp only [reP, imP, map_sum, Complex.ofReal_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [eval_monomial, Finsupp.prod]
    have hprod :
        (∏ i ∈ m.support, ((![(x : ℂ), (y : ℂ)] : Fin 2 → ℂ) i) ^ (m i)) =
          ((∏ i ∈ m.support, ((![x, y] : Fin 2 → ℝ) i) ^ (m i) : ℝ) : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl fun i _ => ?_
      fin_cases i <;> simp
    rw [hprod]
    have hri : G.coeff m = ((G.coeff m).re : ℂ) + Complex.I * ((G.coeff m).im : ℂ) := by
      rw [mul_comm Complex.I]
      exact (Complex.re_add_im (G.coeff m)).symm
    conv_lhs => rw [hri]
    push_cast
    ring
  have hre0 : reP = 0 := by
    apply MvPolynomial.funext
    intro v
    have hv : v = ![v 0, v 1] := by
      ext i; fin_cases i <;> rfl
    rw [hv]
    have h := congrArg Complex.re (hdecomp (v 0) (v 1))
    rw [hG (v 0) (v 1), Complex.zero_re] at h
    simpa using h.symm
  have him0 : imP = 0 := by
    apply MvPolynomial.funext
    intro v
    have hv : v = ![v 0, v 1] := by
      ext i; fin_cases i <;> rfl
    rw [hv]
    have h := congrArg Complex.im (hdecomp (v 0) (v 1))
    rw [hG (v 0) (v 1), Complex.zero_im] at h
    simpa using h.symm
  ext m
  by_cases hm : m ∈ G.support
  · have hrc : (reP.coeff m) = (G.coeff m).re := by
      simp only [reP, coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [hbm]
      · intro h; exact absurd hm h
    have hic : (imP.coeff m) = (G.coeff m).im := by
      simp only [imP, coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [hbm]
      · intro h; exact absurd hm h
    rw [hre0, coeff_zero] at hrc
    rw [him0, coeff_zero] at hic
    apply Complex.ext
    · simpa using hrc.symm
    · simpa using hic.symm
  · rw [MvPolynomial.mem_support_iff, not_not] at hm
    simpa using hm

private theorem eq_of_eval_conj (F₁ F₂ : C2)
    (h : ∀ x y : ℝ,
      eval ![(x : ℂ) + Complex.I * (y : ℂ), (x : ℂ) - Complex.I * (y : ℂ)] F₁ =
      eval ![(x : ℂ) + Complex.I * (y : ℂ), (x : ℂ) - Complex.I * (y : ℂ)] F₂) :
    F₁ = F₂ := by
  have hΨ : Ψ (F₁ - F₂) = 0 := by
    apply eq_zero_of_eval_real
    intro x y
    rw [eval_Ψ, map_sub, h x y, sub_self]
  have hsub : F₁ - F₂ = 0 := by
    have := congrArg Φ hΨ
    rw [Φ_Ψ, map_zero] at this
    exact this
  exact sub_eq_zero.mp hsub

private noncomputable def swapC2 : C2 →ₐ[ℂ] C2 :=
  aeval ![X 1, X 0]

private theorem swapC2_C (c : ℂ) : swapC2 (C c) = C c := aeval_C_eq _ c
private theorem swapC2_X0 : swapC2 (X 0) = X 1 := by simp [swapC2]
private theorem swapC2_X1 : swapC2 (X 1) = X 0 := by simp [swapC2]

private theorem eval_swapC2 (F : C2) (z w : ℂ) :
    eval ![z, w] (swapC2 F) = eval ![w, z] F := by
  have hcomp : (aeval ![z, w]).comp swapC2 = aeval ![w, z] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [swapC2_X0]
    · simp [swapC2_X1]
  exact AlgHom.congr_fun hcomp F

private noncomputable def swapExp (m : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (m 1) + Finsupp.single 1 (m 0)

private theorem swapExp_0 (m : Fin 2 →₀ ℕ) : swapExp m 0 = m 1 := by
  simp [swapExp]

private theorem swapExp_1 (m : Fin 2 →₀ ℕ) : swapExp m 1 = m 0 := by
  simp [swapExp]

private theorem swapExp_swapExp (m : Fin 2 →₀ ℕ) : swapExp (swapExp m) = m := by
  ext i
  fin_cases i <;> simp [swapExp]

private theorem monomial_eq_pow (m : Fin 2 →₀ ℕ) (c : ℂ) :
    (monomial m c : C2) = C c * X 0 ^ (m 0) * X 1 ^ (m 1) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, mul_assoc]

private theorem coeff_swapC2 (F : C2) (m : Fin 2 →₀ ℕ) :
    (swapC2 F).coeff m = F.coeff (swapExp m) := by
  conv_lhs => rw [F.as_sum, map_sum, coeff_sum]
  have hterm : ∀ k ∈ F.support,
      (swapC2 (monomial k (F.coeff k))).coeff m =
        if swapExp k = m then F.coeff k else 0 := by
    intro k _
    rw [monomial_eq_pow]
    simp only [map_mul, map_pow, swapC2_C, swapC2_X0, swapC2_X1]
    have hmon : (C (F.coeff k) * X 1 ^ (k 0) * X 0 ^ (k 1) : C2) =
        monomial (swapExp k) (F.coeff k) := by
      rw [monomial_eq_pow, swapExp_0, swapExp_1]
      ring
    rw [hmon, coeff_monomial]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : swapExp m ∈ F.support
  · rw [Finset.sum_eq_single (swapExp m)]
    · simp [swapExp_swapExp]
    · intro k _ hk
      have hne : swapExp k ≠ m := fun h => hk (by rw [← h, swapExp_swapExp])
      simp [hne]
    · intro h; exact absurd hmem h
  · rw [MvPolynomial.mem_support_iff, not_not] at hmem
    rw [hmem]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hne : swapExp k ≠ m := fun h => by
      have : k = swapExp m := by rw [← h, swapExp_swapExp]
      rw [this, MvPolynomial.mem_support_iff] at hk
      exact hk hmem
    simp [hne]

private theorem eval_map_conj (F : C2) (z w : ℂ) :
    eval ![starRingEnd ℂ z, starRingEnd ℂ w] (MvPolynomial.map (starRingEnd ℂ) F) =
      starRingEnd ℂ (eval ![z, w] F) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, eval_X, hp]
    fin_cases i <;> rfl

private theorem reality_coeff (p : R2) (m : Fin 2 →₀ ℕ) :
    starRingEnd ℂ ((Φ (toC p)).coeff m) = (Φ (toC p)).coeff (swapExp m) := by
  set F := Φ (toC p)
  have heq : swapC2 (MvPolynomial.map (starRingEnd ℂ) F) = F := by
    apply eq_of_eval_conj
    intro x y
    rw [eval_swapC2]
    have h1 : starRingEnd ℂ ((x : ℂ) + Complex.I * (y : ℂ)) = (x : ℂ) - Complex.I * (y : ℂ) := by
      simp [Complex.conj_ofReal]; ring
    have h2 : starRingEnd ℂ ((x : ℂ) - Complex.I * (y : ℂ)) = (x : ℂ) + Complex.I * (y : ℂ) := by
      simp [Complex.conj_ofReal]
    have hvec :
        (![(x : ℂ) - Complex.I * (y : ℂ), (x : ℂ) + Complex.I * (y : ℂ)] : Fin 2 → ℂ) =
        ![starRingEnd ℂ ((x : ℂ) + Complex.I * (y : ℂ)),
          starRingEnd ℂ ((x : ℂ) - Complex.I * (y : ℂ))] := by
      rw [h1, h2]
    rw [hvec, eval_map_conj]
    change starRingEnd ℂ (eval _ (Φ (toC p))) = eval _ (Φ (toC p))
    rw [eval_Φ_toC, Complex.conj_ofReal]
  have hc := congrArg (fun G : C2 => G.coeff (swapExp m)) heq
  rw [coeff_swapC2, swapExp_swapExp, MvPolynomial.coeff_map] at hc
  exact hc

private theorem swap_eq_of_even (p : R2) (he : EvenInY p) :
    swapC2 (Φ (toC p)) = Φ (toC p) := by
  apply eq_of_eval_conj
  intro x y
  rw [eval_swapC2]
  have hvec :
      (![(x : ℂ) - Complex.I * (y : ℂ), (x : ℂ) + Complex.I * (y : ℂ)] : Fin 2 → ℂ) =
      ![(x : ℂ) + Complex.I * ((-y : ℝ) : ℂ), (x : ℂ) - Complex.I * ((-y : ℝ) : ℂ)] := by
    ext i
    fin_cases i <;> (simp; try ring)
  rw [hvec, eval_Φ_toC, eval_Φ_toC, he x y]

private theorem swap_eq_neg_of_odd (p : R2) (ho : OddInY p) :
    swapC2 (Φ (toC p)) = - Φ (toC p) := by
  apply eq_of_eval_conj
  intro x y
  rw [eval_swapC2, map_neg]
  have hvec :
      (![(x : ℂ) - Complex.I * (y : ℂ), (x : ℂ) + Complex.I * (y : ℂ)] : Fin 2 → ℂ) =
      ![(x : ℂ) + Complex.I * ((-y : ℝ) : ℂ), (x : ℂ) - Complex.I * ((-y : ℝ) : ℂ)] := by
    ext i
    fin_cases i <;> (simp; try ring)
  rw [hvec, eval_Φ_toC, eval_Φ_toC, ho x y, Complex.ofReal_neg]

private theorem coeff_im_eq_zero_of_even (p : R2) (he : EvenInY p) (m : Fin 2 →₀ ℕ) :
    ((Φ (toC p)).coeff m).im = 0 := by
  have h1 := reality_coeff p m
  have h2 := congrArg (fun G : C2 => G.coeff m) (swap_eq_of_even p he)
  rw [coeff_swapC2] at h2
  rw [h2] at h1
  have him := congrArg Complex.im h1
  rw [Complex.conj_im] at him
  linarith

private theorem coeff_re_eq_zero_of_odd (p : R2) (ho : OddInY p) (m : Fin 2 →₀ ℕ) :
    ((Φ (toC p)).coeff m).re = 0 := by
  have h1 := reality_coeff p m
  have h2 := congrArg (fun G : C2 => G.coeff m) (swap_eq_neg_of_odd p ho)
  rw [coeff_swapC2, coeff_neg] at h2
  rw [h2] at h1
  have hre := congrArg Complex.re h1
  rw [Complex.conj_re, Complex.neg_re] at hre
  linarith

private theorem rot_divides_exp (n : ℕ) (hn : 1 ≤ n) (p : R2) (hr : RotInvariant n p)
    (m : Fin 2 →₀ ℕ) (hm : (Φ (toC p)).coeff m ≠ 0) :
    n ∣ (max (m 0) (m 1) - min (m 0) (m 1)) := by
  set F := Φ (toC p)
  set θ : ℝ := 2 * Real.pi / (n : ℝ)
  set ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let rotC2 : C2 →ₐ[ℂ] C2 := aeval ![C ζ * X 0, C ζ⁻¹ * X 1]
  have hrot : rotC2 F = F := by
    apply eq_of_eval_conj
    intro x y
    have hcomp :
        (aeval ![(x : ℂ) + Complex.I * (y : ℂ), (x : ℂ) - Complex.I * (y : ℂ)]).comp rotC2 =
          aeval ![ζ * ((x : ℂ) + Complex.I * (y : ℂ)), ζ⁻¹ * ((x : ℂ) - Complex.I * (y : ℂ))] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [rotC2]
      · simp [rotC2]
    have hev :
        eval ![(x : ℂ) + Complex.I * (y : ℂ), (x : ℂ) - Complex.I * (y : ℂ)] (rotC2 F) =
          eval ![ζ * ((x : ℂ) + Complex.I * (y : ℂ)), ζ⁻¹ * ((x : ℂ) - Complex.I * (y : ℂ))] F :=
      AlgHom.congr_fun hcomp F
    rw [hev, ← rot_complex, ← rot_complex_conj]
    change eval _ (Φ (toC p)) = eval _ (Φ (toC p))
    rw [eval_Φ_toC, eval_Φ_toC]
    exact congrArg Complex.ofReal (hr x y)
  have hcoeff : (rotC2 F).coeff m = ζ ^ (m 0) * ζ⁻¹ ^ (m 1) * F.coeff m := by
    conv_lhs => rw [F.as_sum, map_sum, coeff_sum]
    have hterm : ∀ k ∈ F.support,
        (rotC2 (monomial k (F.coeff k))).coeff m =
          if k = m then ζ ^ (k 0) * ζ⁻¹ ^ (k 1) * F.coeff k else 0 := by
      intro k _
      rw [monomial_eq_pow]
      have hC : rotC2 (C (F.coeff k)) = C (F.coeff k) := aeval_C_eq _ _
      have hX0 : rotC2 (X 0) = C ζ * X 0 := by simp [rotC2]
      have hX1 : rotC2 (X 1) = C ζ⁻¹ * X 1 := by simp [rotC2]
      simp only [map_mul, map_pow, hC, hX0, hX1]
      have hmon :
          (C (F.coeff k) * (C ζ * X 0) ^ (k 0) * (C ζ⁻¹ * X 1) ^ (k 1) : C2) =
            monomial k (ζ ^ (k 0) * ζ⁻¹ ^ (k 1) * F.coeff k) := by
        rw [monomial_eq_pow, mul_pow, mul_pow, ← map_pow, ← map_pow, map_mul, map_mul]
        ring
      rw [hmon, coeff_monomial]
    rw [Finset.sum_congr rfl hterm]
    have hmem : m ∈ F.support := MvPolynomial.mem_support_iff.mpr hm
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd hmem h
  have hmul : ζ ^ (m 0) * ζ⁻¹ ^ (m 1) * F.coeff m = F.coeff m := by
    rw [← hcoeff, hrot]
  have hzeta : ζ ^ (m 0) * ζ⁻¹ ^ (m 1) = 1 :=
    mul_right_cancel₀ hm (by simpa using hmul)
  have hexp_eq :
      Complex.exp (((m 0 : ℤ) - (m 1 : ℤ) : ℤ) * ((θ : ℂ) * Complex.I)) = 1 := by
    have h1 : ζ ^ (m 0) = Complex.exp ((m 0 : ℂ) * ((θ : ℂ) * Complex.I)) := by
      simp only [ζ, ← Complex.exp_nat_mul]
    have h2 : ζ⁻¹ ^ (m 1) = Complex.exp (-((m 1 : ℂ) * ((θ : ℂ) * Complex.I))) := by
      simp only [ζ, ← Complex.exp_neg, ← Complex.exp_nat_mul, mul_neg]
    rw [h1, h2, ← Complex.exp_add] at hzeta
    convert hzeta using 2
    push_cast
    ring
  rw [Complex.exp_eq_one_iff] at hexp_eq
  obtain ⟨k, hk⟩ := hexp_eq
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkC : (((m 0 : ℤ) - (m 1 : ℤ) : ℤ) : ℂ) = (k : ℂ) * (n : ℂ) := by
    have hsimp :
        (((m 0 : ℤ) - (m 1 : ℤ) : ℤ) : ℂ) * ((θ : ℂ) * Complex.I) =
          ((((m 0 : ℤ) - (m 1 : ℤ) : ℤ) : ℂ) / (n : ℂ)) * (2 * Real.pi * Complex.I) := by
      simp only [θ]
      push_cast
      ring
    rw [hsimp] at hk
    have hdiv := mul_right_cancel₀ h2piI hk
    exact (div_eq_iff hnC).mp hdiv
  have hkZ : (m 0 : ℤ) - (m 1 : ℤ) = k * (n : ℤ) := by
    exact_mod_cast hkC
  rcases le_total (m 1) (m 0) with h10 | h01
  · rw [max_eq_left h10, min_eq_right h10]
    have hsubZ : ((m 0 - m 1 : ℕ) : ℤ) = k * (n : ℤ) := by
      rw [Nat.cast_sub h10]
      exact hkZ
    have hk0 : 0 ≤ k := by nlinarith
    refine ⟨k.toNat, ?_⟩
    have : ((m 0 - m 1 : ℕ) : ℤ) = ((n * k.toNat : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg hk0]
      linarith
    exact_mod_cast this
  · rw [max_eq_right h01, min_eq_left h01]
    have hsubZ : ((m 1 - m 0 : ℕ) : ℤ) = (-k) * (n : ℤ) := by
      rw [Nat.cast_sub h01]
      linarith
    have hk0 : 0 ≤ -k := by nlinarith
    refine ⟨(-k).toNat, ?_⟩
    have : ((m 1 - m 0 : ℕ) : ℤ) = ((n * (-k).toNat : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg hk0]
      linarith
    exact_mod_cast this

private noncomputable def chebS (n : ℕ) : ℕ → R2
  | 0 => 2
  | 1 => 2 * X 1
  | k + 2 => 2 * X 1 * chebS n (k + 1) - X 0 ^ n * chebS n k

private noncomputable def chebT (n : ℕ) : ℕ → R2
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 * X 1 * chebT n (k + 1) - X 0 ^ n * chebT n k

private theorem aeval_rSq_rePow_X0 (n : ℕ) : aeval ![rSq, rePow n] (X 0 : R2) = rSq := by
  simp
private theorem aeval_rSq_rePow_X1 (n : ℕ) : aeval ![rSq, rePow n] (X 1 : R2) = rePow n := by
  simp

private noncomputable def imgMap (n : ℕ) : C2 →ₐ[ℂ] C2 :=
  aeval ![((X 0 : C2) * X 1), C (1 / 2 : ℂ) * (X 0 ^ n + X 1 ^ n)]

private theorem imgMap_C (n : ℕ) (c : ℂ) : imgMap n (C c) = C c := aeval_C_eq _ c
private theorem imgMap_X0 (n : ℕ) : imgMap n (X 0) = (X 0 : C2) * X 1 := by simp [imgMap]
private theorem imgMap_X1 (n : ℕ) : imgMap n (X 1) = C (1 / 2 : ℂ) * (X 0 ^ n + X 1 ^ n) := by
  simp [imgMap]

private theorem Φ_toC_aeval_apply (n : ℕ) (Q : R2) :
    Φ (toC (aeval ![rSq, rePow n] Q)) = imgMap n (toC Q) := by
  induction Q using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C_eq, toC_C, Φ_C, imgMap_C]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, hp, toC_X]
    congr 1
    fin_cases i
    · change Φ (toC (aeval ![rSq, rePow n] (X 0))) = imgMap n (X 0)
      rw [aeval_rSq_rePow_X0, Φ_toC_rSq, imgMap_X0]
    · change Φ (toC (aeval ![rSq, rePow n] (X 1))) = imgMap n (X 1)
      rw [aeval_rSq_rePow_X1, Φ_toC_rePow, imgMap_X1]

private theorem Φ_toC_chebS (n k : ℕ) :
    Φ (toC (aeval ![rSq, rePow n] (chebS n k))) = X 0 ^ (k * n) + X 1 ^ (k * n) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      simp only [chebS, map_ofNat, zero_mul, pow_zero]
      ring
    | 1 =>
      simp only [chebS, map_mul, map_ofNat, aeval_rSq_rePow_X1, Φ_toC_rePow, one_mul]
      rw [← mul_assoc]
      have h2 : (2 : C2) * C (1 / 2 : ℂ) = 1 := by
        rw [show (2 : C2) = C (2 : ℂ) by rw [map_ofNat], ← map_mul]
        norm_num
      rw [h2, one_mul]
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      simp only [chebS, map_sub, map_mul, map_pow, map_ofNat, aeval_rSq_rePow_X0,
        aeval_rSq_rePow_X1, Φ_toC_rSq, Φ_toC_rePow, h1, h0]
      have h2 : (2 : C2) * C (1 / 2 : ℂ) = 1 := by
        rw [show (2 : C2) = C (2 : ℂ) by rw [map_ofNat], ← map_mul]
        norm_num
      have hmul : (2 : C2) * (C (1 / 2 : ℂ) * (X 0 ^ n + X 1 ^ n)) = X 0 ^ n + X 1 ^ n := by
        rw [← mul_assoc, h2, one_mul]
      rw [hmul, show (k + 2) * n = (k + 1) * n + n by ring,
        show (k + 1) * n = k * n + n by ring, pow_add, pow_add, mul_pow]
      ring

private theorem Φ_toC_chebT (n k : ℕ) :
    (X 0 ^ n - X 1 ^ n : C2) * Φ (toC (aeval ![rSq, rePow n] (chebT n k))) =
      X 0 ^ (k * n) - X 1 ^ (k * n) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      simp [chebT]
    | 1 =>
      simp [chebT]
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      simp only [chebT, map_sub, map_mul, map_pow, map_ofNat, aeval_rSq_rePow_X0,
        aeval_rSq_rePow_X1, Φ_toC_rSq, Φ_toC_rePow]
      have h2 : (2 : C2) * C (1 / 2 : ℂ) = 1 := by
        rw [show (2 : C2) = C (2 : ℂ) by rw [map_ofNat], ← map_mul]
        norm_num
      have hmul : (2 : C2) * (C (1 / 2 : ℂ) * (X 0 ^ n + X 1 ^ n)) = X 0 ^ n + X 1 ^ n := by
        rw [← mul_assoc, h2, one_mul]
      rw [hmul, mul_sub]
      have t1 : (X 0 ^ n - X 1 ^ n) * ((X 0 ^ n + X 1 ^ n) *
          Φ (toC (aeval ![rSq, rePow n] (chebT n (k + 1))))) =
          (X 0 ^ n + X 1 ^ n) * (X 0 ^ ((k + 1) * n) - X 1 ^ ((k + 1) * n)) := by
        rw [← h1]; ring
      have t0 : (X 0 ^ n - X 1 ^ n) * ((X 0 * X 1) ^ n *
          Φ (toC (aeval ![rSq, rePow n] (chebT n k)))) =
          (X 0 * X 1) ^ n * (X 0 ^ (k * n) - X 1 ^ (k * n)) := by
        rw [← h0]; ring
      rw [t1, t0, show (k + 2) * n = (k + 1) * n + n by ring,
        show (k + 1) * n = k * n + n by ring, pow_add, pow_add, mul_pow]
      ring

private theorem aeval_rSq_rePow_injective (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (aeval ![rSq, rePow n] : R2 →ₐ[ℝ] R2) := by
  rw [injective_iff_map_eq_zero]
  intro Q hQ
  by_contra hQne
  have hsupp : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQne
  obtain ⟨m₀, hm₀, hm₀max⟩ := Q.support.exists_max_image (fun m : Fin 2 →₀ ℕ => m 1) hsupp
  set a₀ := m₀ 0
  set d := m₀ 1
  set target : Fin 2 →₀ ℕ := Finsupp.single 0 (a₀ + d * n) + Finsupp.single 1 a₀
  have hG0 : imgMap n (toC Q) = 0 := by
    rw [← Φ_toC_aeval_apply, hQ, map_zero, map_zero]
  have hcoeff0 : (imgMap n (toC Q)).coeff target = 0 := by
    rw [hG0, coeff_zero]
  have hexpand :
      (imgMap n (toC Q)).coeff target =
        ∑ m ∈ Q.support,
          (C (((Q.coeff m : ℝ) : ℂ) * (1 / 2 : ℂ) ^ (m 1)) * (X 0 * X 1) ^ (m 0) *
            (X 0 ^ n + X 1 ^ n) ^ (m 1) : C2).coeff target := by
    conv_lhs => rw [Q.as_sum, map_sum, map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm_eq : (monomial m (Q.coeff m) : R2) = C (Q.coeff m) * X 0 ^ (m 0) * X 1 ^ (m 1) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, mul_assoc]
    rw [hm_eq]
    simp only [map_mul, map_pow, toC_C, toC_X, imgMap_C, imgMap_X0, imgMap_X1]
    congr 1
    rw [mul_pow (C (1 / 2 : ℂ)), ← map_pow]
    ring
  have hterm : ∀ m ∈ Q.support,
      (C (((Q.coeff m : ℝ) : ℂ) * (1 / 2 : ℂ) ^ (m 1)) * (X 0 * X 1) ^ (m 0) *
        (X 0 ^ n + X 1 ^ n) ^ (m 1) : C2).coeff target =
        if m = m₀ then ((Q.coeff m₀ : ℝ) : ℂ) * (1 / 2 : ℂ) ^ d else 0 := by
    intro m hm
    rw [add_pow, Finset.mul_sum, coeff_sum]
    have hinner : ∀ r ∈ Finset.range (m 1 + 1),
        (C (((Q.coeff m : ℝ) : ℂ) * (1 / 2 : ℂ) ^ (m 1)) * (X 0 * X 1) ^ (m 0) *
          (((X 0 : C2) ^ n) ^ r * ((X 1 : C2) ^ n) ^ (m 1 - r) * (((m 1).choose r : ℕ) : C2)) : C2).coeff target =
          if m = m₀ ∧ r = d then ((Q.coeff m₀ : ℝ) : ℂ) * (1 / 2 : ℂ) ^ d else 0 := by
      intro r hr
      have hrle : r ≤ m 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hmle : m 1 ≤ d := hm₀max m hm
      let expMR : Fin 2 →₀ ℕ :=
        Finsupp.single 0 (m 0 + n * r) + Finsupp.single 1 (m 0 + n * (m 1 - r))
      have hmon :
          (C (((Q.coeff m : ℝ) : ℂ) * (1 / 2 : ℂ) ^ (m 1)) * (X 0 * X 1) ^ (m 0) *
            (((X 0 : C2) ^ n) ^ r * ((X 1 : C2) ^ n) ^ (m 1 - r) * (((m 1).choose r : ℕ) : C2)) : C2) =
            monomial expMR (((Q.coeff m : ℝ) : ℂ) * (1 / 2 : ℂ) ^ (m 1) * ((m 1).choose r : ℂ)) := by
        rw [monomial_eq_pow]
        have he0 : expMR 0 = m 0 + n * r := by simp [expMR]
        have he1 : expMR 1 = m 0 + n * (m 1 - r) := by simp [expMR]
        have hch : (((m 1).choose r : ℕ) : C2) = C (((m 1).choose r : ℕ) : ℂ) := by rw [map_natCast]
        rw [he0, he1, mul_pow, pow_add, pow_add, pow_mul, pow_mul, hch]
        simp only [map_mul]
        ring
      rw [hmon, coeff_monomial]
      by_cases hEq : expMR = target
      · have h0 : m 0 + n * r = a₀ + d * n := by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hEq
          simpa [expMR, target] using this
        have h1 : m 0 + n * (m 1 - r) = a₀ := by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hEq
          simpa [expMR, target] using this
        have hrd : r = d ∧ m 1 = d := by
          have hdiff : n * r = d * n + n * (m 1 - r) := by omega
          have hcancel : r = d + (m 1 - r) := by nlinarith
          omega
        have hm0eq : m 0 = a₀ := by
          rw [hrd.1, hrd.2, Nat.sub_self, mul_zero, add_zero] at h1
          exact h1
        have hmeq : m = m₀ := by
          ext i
          fin_cases i
          · exact hm0eq
          · exact hrd.2
        simp [hEq, hmeq, hrd.1, d, Nat.choose_self]
      · have hnot : ¬ (m = m₀ ∧ r = d) := by
          rintro ⟨rfl, rfl⟩
          apply hEq
          ext i
          fin_cases i
          · simp [expMR, target, a₀, d, mul_comm]
          · simp [expMR, target, a₀, d]
        simp [hEq, hnot]
    rw [Finset.sum_congr rfl hinner]
    by_cases hmeq : m = m₀
    · subst hmeq
      simp only [true_and, ↓reduceIte]
      rw [Finset.sum_eq_single d]
      · simp
      · intro r _ hrd; simp [hrd]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h
    · simp [hmeq]
  rw [hexpand, Finset.sum_congr rfl hterm, Finset.sum_eq_single m₀] at hcoeff0
  · simp only [↓reduceIte] at hcoeff0
    have hcoeff_ne : ((Q.coeff m₀ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hm₀)
    have hhalf_ne : ((1 / 2 : ℂ) ^ d) ≠ 0 := pow_ne_zero d (by norm_num)
    exact mul_ne_zero hcoeff_ne hhalf_ne hcoeff0
  · intro m _ hm; simp [hm]
  · intro h; exact absurd hm₀ h

private theorem symm_add_eq (a b : ℕ) :
    ((X 0 : C2) * X 1) ^ (min a b) *
        ((X 0 : C2) ^ (max a b - min a b) + (X 1 : C2) ^ (max a b - min a b)) =
      (X 0 : C2) ^ a * X 1 ^ b + X 0 ^ b * X 1 ^ a := by
  rcases le_total b a with hba | hab
  · rw [max_eq_left hba, min_eq_right hba, mul_pow, mul_add]
    have ha : b + (a - b) = a := by omega
    calc
      (X 0 : C2) ^ b * X 1 ^ b * X 0 ^ (a - b) + (X 0 : C2) ^ b * X 1 ^ b * X 1 ^ (a - b)
          = (X 0 : C2) ^ (b + (a - b)) * X 1 ^ b + (X 0 : C2) ^ b * X 1 ^ (b + (a - b)) := by
            rw [pow_add, pow_add]; ring
      _ = (X 0 : C2) ^ a * X 1 ^ b + X 0 ^ b * X 1 ^ a := by rw [ha]
  · rw [max_eq_right hab, min_eq_left hab, mul_pow, mul_add]
    have ha : a + (b - a) = b := by omega
    calc
      (X 0 : C2) ^ a * X 1 ^ a * X 0 ^ (b - a) + (X 0 : C2) ^ a * X 1 ^ a * X 1 ^ (b - a)
          = (X 0 : C2) ^ (a + (b - a)) * X 1 ^ a + (X 0 : C2) ^ a * X 1 ^ (a + (b - a)) := by
            rw [pow_add, pow_add]; ring
      _ = (X 0 : C2) ^ a * X 1 ^ b + X 0 ^ b * X 1 ^ a := by rw [ha]; ring

private theorem symm_sub_eq (a b : ℕ) :
    C (((if b ≤ a then (1 : ℝ) else -1) : ℝ) : ℂ) * ((X 0 : C2) * X 1) ^ (min a b) *
        ((X 0 : C2) ^ (max a b - min a b) - (X 1 : C2) ^ (max a b - min a b)) =
      (X 0 : C2) ^ a * X 1 ^ b - X 0 ^ b * X 1 ^ a := by
  rcases le_total b a with hba | hab
  · rw [if_pos hba, max_eq_left hba, min_eq_right hba, mul_pow, Complex.ofReal_one, map_one,
      one_mul, mul_sub]
    have ha : b + (a - b) = a := by omega
    calc
      (X 0 : C2) ^ b * X 1 ^ b * X 0 ^ (a - b) - (X 0 : C2) ^ b * X 1 ^ b * X 1 ^ (a - b)
          = (X 0 : C2) ^ (b + (a - b)) * X 1 ^ b - (X 0 : C2) ^ b * X 1 ^ (b + (a - b)) := by
            rw [pow_add, pow_add]; ring
      _ = (X 0 : C2) ^ a * X 1 ^ b - X 0 ^ b * X 1 ^ a := by rw [ha]
  · by_cases heq : b = a
    · subst heq; simp
    · have hlt : ¬ b ≤ a := by omega
      rw [if_neg hlt, max_eq_right hab, min_eq_left hab, mul_pow, Complex.ofReal_neg,
        Complex.ofReal_one, map_neg, map_one, neg_one_mul, neg_mul, mul_sub]
      have ha : a + (b - a) = b := by omega
      calc
        -((X 0 : C2) ^ a * X 1 ^ a * X 0 ^ (b - a) - (X 0 : C2) ^ a * X 1 ^ a * X 1 ^ (b - a))
            = (X 0 : C2) ^ a * X 1 ^ (a + (b - a)) - (X 0 : C2) ^ (a + (b - a)) * X 1 ^ a := by
              rw [pow_add, pow_add]; ring
        _ = (X 0 : C2) ^ a * X 1 ^ b - X 0 ^ b * X 1 ^ a := by rw [ha]

private theorem exists_even (n : ℕ) (hn : 1 ≤ n) (p : R2) (hr : RotInvariant n p) (he : EvenInY p) :
    ∃ Q : R2, p = aeval ![rSq, rePow n] Q := by
  set F := Φ (toC p)
  let Q : R2 :=
    C (1 / 2 : ℝ) * ∑ m ∈ F.support,
      C (F.coeff m).re * X 0 ^ (min (m 0) (m 1)) *
        chebS n ((max (m 0) (m 1) - min (m 0) (m 1)) / n)
  refine ⟨Q, ?_⟩
  apply toC_injective
  apply Φ_injective
  symm
  have h2F : (C (2 : ℂ) : C2) * F = F + swapC2 F := by
    rw [swap_eq_of_even p he, map_ofNat]
    ring
  have h2F_sum :
      (C (2 : ℂ) : C2) * F =
        ∑ m ∈ F.support, C ((F.coeff m).re : ℂ) *
          (X 0 ^ (m 0) * X 1 ^ (m 1) + X 0 ^ (m 1) * X 1 ^ (m 0)) := by
    rw [h2F]
    conv_lhs => rw [F.as_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [monomial_eq_pow]
    have hre : F.coeff m = ((F.coeff m).re : ℂ) := by
      have him := coeff_im_eq_zero_of_even p he m
      have h := (Complex.re_add_im (F.coeff m)).symm
      rw [him] at h
      simpa using h
    simp only [map_mul, map_pow, swapC2_C, swapC2_X0, swapC2_X1]
    conv_lhs => rw [hre]
    ring
  have hQ_img :
      Φ (toC (aeval ![rSq, rePow n] Q)) =
        C (1 / 2 : ℂ) * ∑ m ∈ F.support, C ((F.coeff m).re : ℂ) *
          (X 0 ^ (m 0) * X 1 ^ (m 1) + X 0 ^ (m 1) * X 1 ^ (m 0)) := by
    simp only [Q, map_mul, map_sum, map_pow, aeval_C_eq, aeval_rSq_rePow_X0, toC_C, Φ_C,
      Φ_toC_rSq, Φ_toC_chebS]
    have hhalf : (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by push_cast; rfl
    rw [hhalf]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdiv := rot_divides_exp n hn p hr m (MvPolynomial.mem_support_iff.mp hm)
    have hmul_div : (max (m 0) (m 1) - min (m 0) (m 1)) / n * n =
        max (m 0) (m 1) - min (m 0) (m 1) := Nat.div_mul_cancel hdiv
    rw [hmul_div, mul_assoc, symm_add_eq]
  rw [hQ_img, ← h2F_sum, ← mul_assoc, ← map_mul]
  have h1 : (1 / 2 : ℂ) * 2 = 1 := by norm_num
  rw [h1, map_one, one_mul]

private theorem exists_odd (n : ℕ) (hn : 1 ≤ n) (p : R2) (hr : RotInvariant n p) (ho : OddInY p) :
    ∃ Q : R2, p = imPow n * aeval ![rSq, rePow n] Q := by
  set F := Φ (toC p)
  let sgn (m : Fin 2 →₀ ℕ) : ℝ := if m 1 ≤ m 0 then 1 else -1
  let Q : R2 :=
    ∑ m ∈ F.support,
      C (-(sgn m) * (F.coeff m).im) * X 0 ^ (min (m 0) (m 1)) *
        chebT n ((max (m 0) (m 1) - min (m 0) (m 1)) / n)
  refine ⟨Q, ?_⟩
  apply toC_injective
  apply Φ_injective
  symm
  have h2F : (C (2 : ℂ) : C2) * F = F - swapC2 F := by
    rw [swap_eq_neg_of_odd p ho, map_ofNat]
    ring
  have h2F_sum :
      (C (2 : ℂ) : C2) * F =
        ∑ m ∈ F.support, C (Complex.I * ((F.coeff m).im : ℂ)) *
          (X 0 ^ (m 0) * X 1 ^ (m 1) - X 0 ^ (m 1) * X 1 ^ (m 0)) := by
    rw [h2F]
    conv_lhs => rw [F.as_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [monomial_eq_pow]
    have him : F.coeff m = Complex.I * ((F.coeff m).im : ℂ) := by
      have hre := coeff_re_eq_zero_of_odd p ho m
      have h := (Complex.re_add_im (F.coeff m)).symm
      rw [hre] at h
      simpa [mul_comm] using h
    simp only [map_mul, map_pow, swapC2_C, swapC2_X0, swapC2_X1]
    conv_lhs => rw [him]
    rw [map_mul]
    ring
  have hQ_img :
      Φ (toC (imPow n * aeval ![rSq, rePow n] Q)) =
        C (1 / 2 : ℂ) * ∑ m ∈ F.support, C (Complex.I * ((F.coeff m).im : ℂ)) *
          (X 0 ^ (m 0) * X 1 ^ (m 1) - X 0 ^ (m 1) * X 1 ^ (m 0)) := by
    rw [map_mul, map_mul, Φ_toC_imPow]
    rw [show aeval ![rSq, rePow n] Q =
        ∑ m ∈ F.support,
          C (-(sgn m) * (F.coeff m).im) * rSq ^ (min (m 0) (m 1)) *
            aeval ![rSq, rePow n] (chebT n ((max (m 0) (m 1) - min (m 0) (m 1)) / n)) by
      simp only [Q, map_sum, map_mul, map_pow, aeval_C_eq, aeval_rSq_rePow_X0]]
    rw [map_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, toC_C, Φ_C, Φ_toC_rSq]
    have hdiv := rot_divides_exp n hn p hr m (MvPolynomial.mem_support_iff.mp hm)
    have hmul_div : (max (m 0) (m 1) - min (m 0) (m 1)) / n * n =
        max (m 0) (m 1) - min (m 0) (m 1) := Nat.div_mul_cancel hdiv
    have hT := Φ_toC_chebT n ((max (m 0) (m 1) - min (m 0) (m 1)) / n)
    rw [hmul_div] at hT
    have hsc :
        (-Complex.I / 2 : ℂ) * ((-(sgn m) * (F.coeff m).im : ℝ) : ℂ) =
          (1 / 2 : ℂ) * (Complex.I * ((F.coeff m).im : ℂ)) * ((sgn m : ℝ) : ℂ) := by
      push_cast; ring
    calc
      ((C (-Complex.I / 2) : C2) * (X 0 ^ n - X 1 ^ n)) *
          (C ((-(sgn m) * (F.coeff m).im : ℝ) : ℂ) * (X 0 * X 1) ^ (min (m 0) (m 1)) *
            Φ (toC (aeval ![rSq, rePow n] (chebT n ((max (m 0) (m 1) - min (m 0) (m 1)) / n)))))
          = ((C (-Complex.I / 2) : C2) * C ((-(sgn m) * (F.coeff m).im : ℝ) : ℂ)) *
              (X 0 * X 1) ^ (min (m 0) (m 1)) *
              (((X 0 : C2) ^ n - X 1 ^ n) *
                Φ (toC (aeval ![rSq, rePow n] (chebT n ((max (m 0) (m 1) - min (m 0) (m 1)) / n))))) := by
              ring
      _ = (C ((-Complex.I / 2 : ℂ) * ((-(sgn m) * (F.coeff m).im : ℝ) : ℂ)) : C2) *
            (X 0 * X 1) ^ (min (m 0) (m 1)) *
            ((X 0 : C2) ^ (max (m 0) (m 1) - min (m 0) (m 1)) -
              X 1 ^ (max (m 0) (m 1) - min (m 0) (m 1))) := by
            rw [← map_mul, hT]
      _ = (C (1 / 2 : ℂ) : C2) * C (Complex.I * ((F.coeff m).im : ℂ)) *
            (C ((sgn m : ℝ) : ℂ) * ((X 0 : C2) * X 1) ^ (min (m 0) (m 1)) *
              ((X 0 : C2) ^ (max (m 0) (m 1) - min (m 0) (m 1)) -
                X 1 ^ (max (m 0) (m 1) - min (m 0) (m 1)))) := by
            rw [hsc, map_mul, map_mul]; ring
      _ = (C (1 / 2 : ℂ) : C2) * (C (Complex.I * ((F.coeff m).im : ℂ)) *
            ((X 0 : C2) ^ (m 0) * X 1 ^ (m 1) - X 0 ^ (m 1) * X 1 ^ (m 0))) := by
            rw [symm_sub_eq (m 0) (m 1)]; ring
  rw [hQ_img, ← h2F_sum, ← mul_assoc, ← map_mul]
  have h1 : (1 / 2 : ℂ) * 2 = 1 := by norm_num
  rw [h1, map_one, one_mul]

private theorem part3 (n : ℕ) (hn : 1 ≤ n) (p : R2) :
    (RotInvariant n p ∧ EvenInY p) ↔ ∃! Q : R2, p = aeval ![rSq, rePow n] Q := by
  constructor
  · rintro ⟨hr, he⟩
    obtain ⟨Q, hQ⟩ := exists_even n hn p hr he
    exact ⟨Q, hQ, fun Q' hQ' => (aeval_rSq_rePow_injective n hn (hQ'.symm.trans hQ))⟩
  · rintro ⟨Q, rfl, _⟩
    exact rot_even_aeval n hn Q

private theorem part4 (n : ℕ) (hn : 1 ≤ n) (p : R2) :
    (RotInvariant n p ∧ OddInY p) ↔ ∃! Q : R2, p = imPow n * aeval ![rSq, rePow n] Q := by
  have him := part2 n hn
  constructor
  · rintro ⟨hr, ho⟩
    obtain ⟨Q, hQ⟩ := exists_odd n hn p hr ho
    refine ⟨Q, hQ, fun Q' hQ' => ?_⟩
    have heq : imPow n * aeval ![rSq, rePow n] Q' = imPow n * aeval ![rSq, rePow n] Q :=
      hQ'.symm.trans hQ
    exact aeval_rSq_rePow_injective n hn (mul_left_cancel₀ him.1 heq)
  · rintro ⟨Q, rfl, _⟩
    have hQ := rot_even_aeval n hn Q
    constructor
    · intro x y
      simp only [map_mul]
      rw [him.2.1 x y, hQ.1 x y]
    · intro x y
      simp only [map_mul]
      rw [him.2.2 x y, hQ.2 x y]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_184928_c2.main := by
  refine ⟨?_, part2, part3, part4⟩
  intro h
  have h4 := part2 4 (by omega)
  have hodd := (h 4 (by omega) (imPow 4) h4.1 h4.2.1 h4.2.2).1
  exact Nat.not_odd_iff_even.mpr (by decide : Even 4) hodd
