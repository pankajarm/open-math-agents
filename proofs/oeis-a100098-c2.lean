import OMAStatements.S_oeis_a100098_c2

/-!
# Proof of `oeis-a100098-c2`

- Part 1 (`parent_rec`): Mathar's recurrence for the parent algebraic g.f. sequence `a`,
  preserved from `proofs/oeis-a100098.lean` (first proof PR 19505 by `@pattie7703`; shortened on
  main by `@romechenko`, `@kristianstoyl`, `@jacksundaynature`, `@Lede-dev`, and `@Ixionnyu`).
- Part 2 (`aInvCheb_eq_a`): Split `b(m) = ((if m = 0 then 1 else 0) + 2^m) / 2` to decompose
  `2 * AInvCheb = F0 + H`, where `F0 = ∑ C(2k, k) X^(2k)` and `H = ∑ (∑ C(n, k) 2^(n - 2k)) X^n`.
  Prove `F0 * S = 1` via the ODE `(1 - 4X^2) * F0' = 4X * F0`, prove `(2 - 5X) * H = (1 - X) * F0 + 1`
  via Pascal's identity on the binomial sum, and combine to deduce
  `(4 - 2X - 20X^2) * AInvCheb = 1 + 2X + 3*S`, hence `aInvCheb n = a n` for all `n`.
- Part 3 (`invCheb_rec`, `cheb_inv`, `gf_first`): Immediate from `aInvCheb = a`, algebraic
  substitution `X ↦ X / (1 + X^2)`, and factorization of `4 - 2X - 20X^2`.

Credit: `@pankajarm`; extending `oeis-a100098` by `@vivanpoddar` (statement, PR 17437),
`@pattie7703` (first proof, PR 19505), `@romechenko` (PR 47535), `@kristianstoyl` (PR 56444),
`@jacksundaynature` (PR 130624), `@Lede-dev` (PR 191545), and `@Ixionnyu` (PR 384425).
-/

namespace A100098C2

open PowerSeries OMA.S_oeis_a100098_c2

private lemma S_sq : S ^ 2 = R := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [S, ← subst_pow u, sq, ← binomialSeries_add,
    show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat]
  simp [← coe_substAlgHom u, substAlgHom_X]

private lemma constantCoeff_subst_eq {f u : ℚ⟦X⟧} (hu0 : u.constantCoeff = 0) :
    constantCoeff (f.subst u) = constantCoeff f := by
  have hu : HasSubst u := .of_constantCoeff_zero' hu0
  have hf : (f - C (constantCoeff f)).constantCoeff = 0 := by simp
  have h0 := PowerSeries.constantCoeff_subst_eq_zero hu0 (f - C (constantCoeff f)) hf
  rw [← coe_substAlgHom hu, map_sub] at h0
  change constantCoeff ((substAlgHom hu) f - (substAlgHom hu) (algebraMap ℚ ℚ⟦X⟧ (constantCoeff f))) = 0 at h0
  rw [AlgHom.commutes, coe_substAlgHom hu] at h0
  change constantCoeff (f.subst u - C (constantCoeff f)) = 0 at h0
  simp only [map_sub, constantCoeff_C] at h0
  exact sub_eq_zero.mp h0

private lemma S_constantCoeff : constantCoeff S = 1 := by
  rw [S, constantCoeff_subst_eq (by simp [R])]
  simp [PowerSeries.binomialSeries]

private lemma parent_rec : ∀ n : ℕ, 3 ≤ n →
    (2 * (n : ℚ)) * a n + (-5 * (n : ℚ) + 4) * a (n - 1) + (-8 * (n : ℚ) + 6) * a (n - 2)
      + (20 * (n : ℚ) - 40) * a (n - 3) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have g := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 e.symm
  have elimRoot {B P V : ℚ⟦X⟧} (eq : B = P + V * S) :
      2 * R * V * d⁄dX ℚ (B - P) = (2 * R * d⁄dX ℚ V + V * d⁄dX ℚ R) * (B - P) := by
    rw [eq, ← S_sq]
    simp
    ring
  have h := elimRoot g
  simp [R, ← map_ofNat C] at h
  simp only [map_ofNat] at h
  have key : (24 - 60 * X - 96 * X ^ 2 + 240 * X ^ 3) * X * d⁄dX ℚ G +
      (-12 * X - 120 * X ^ 2 + 240 * X ^ 3) * G = 12 * X := by
    apply mul_left_cancel₀
      (show (1 + 2 * X : ℚ⟦X⟧) ≠ 0 from fun z => by simpa using congrArg constantCoeff z)
    linear_combination X * h
  have c := congrArg (coeff (k + 3)) key
  rcases k with _ | k <;>
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_derivative, coeff_X_pow_mul', add_assoc] at c ⊢ <;>
  linarith

private def f0 (n : ℕ) : ℚ :=
  if Even n then (Nat.choose n (n / 2) : ℚ) else 0

private noncomputable def F0 : PowerSeries ℚ :=
  PowerSeries.mk f0

private def hseq (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n / 2 + 1), (Nat.choose n k : ℚ) * (2 : ℚ) ^ (n - 2 * k)

private noncomputable def H : PowerSeries ℚ :=
  PowerSeries.mk hseq

private lemma central_choose_step (k : ℕ) :
    (2 * k + 2) * Nat.choose (2 * k + 2) (k + 1) =
      4 * (2 * k + 1) * Nat.choose (2 * k) k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * k + 2 by omega)
  rw [show 2 * k - k = k by omega] at h1
  rw [show 2 * k + 2 - (k + 1) = k + 1 by omega] at h2
  have hfac1 : (2 * k + 2).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hfac2 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hpos : 0 < (k + 1) * (k.factorial * k.factorial) := by positivity
  have hmul : (2 * k + 2) * Nat.choose (2 * k + 2) (k + 1) * ((k + 1) * (k.factorial * k.factorial)) =
      4 * (2 * k + 1) * Nat.choose (2 * k) k * ((k + 1) * (k.factorial * k.factorial)) := by
    have heq : Nat.choose (2 * k + 2) (k + 1) * ((k + 1) * k.factorial) * ((k + 1) * k.factorial) =
        (2 * k + 2) * (2 * k + 1) * (Nat.choose (2 * k) k * k.factorial * k.factorial) := by
      rw [← hfac2, h2, hfac1, h1]
    nlinarith
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private lemma F0_ode : (1 - 4 * (X : ℚ⟦X⟧) ^ 2) * d⁄dX ℚ F0 = 4 * X * F0 := by
  have h4 : (4 : ℚ⟦X⟧) = C 4 := (map_ofNat (C (R := ℚ)) 4).symm
  ext n
  have hl : (1 - 4 * (X : ℚ⟦X⟧) ^ 2) * d⁄dX ℚ F0 =
      d⁄dX ℚ F0 - C 4 * (X ^ 2 * d⁄dX ℚ F0) := by
    rw [← h4]; ring
  have hr : 4 * (X : ℚ⟦X⟧) * F0 = C 4 * (X * F0) := by
    rw [← h4]; ring
  rw [hl, hr]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · cases k with
    | zero =>
      simp only [Nat.add_zero, map_sub, coeff_C_mul, coeff_zero_eq_constantCoeff, map_mul,
        map_pow, constantCoeff_X, zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, sub_zero]
      rw [← coeff_zero_eq_constantCoeff, coeff_derivative]
      simp [F0, f0]
    | succ j =>
      have hodd1 : ¬ Even (2 * j + 3) := by rw [Nat.even_iff]; omega
      have hodd2 : ¬ Even (2 * j + 1) := by rw [Nat.even_iff]; omega
      have hcoeff : coeff (j + 1 + (j + 1)) (X ^ 2 * d⁄dX ℚ F0) =
          coeff (2 * j) (d⁄dX ℚ F0) := by
        rw [show j + 1 + (j + 1) = 2 * j + 2 by omega, coeff_X_pow_mul']
        simp
      have hcoeff2 : coeff (j + 1 + (j + 1)) (X * F0) = coeff (2 * j + 1) F0 := by
        rw [show j + 1 + (j + 1) = (2 * j + 1) + 1 by omega, coeff_succ_X_mul]
      simp only [map_sub, coeff_C_mul, hcoeff, hcoeff2]
      rw [show j + 1 + (j + 1) = 2 * j + 2 by omega]
      simp [F0, f0, coeff_derivative, hodd1, hodd2]
  · cases k with
    | zero =>
      have h0 : coeff 1 ((X : ℚ⟦X⟧) ^ 2 * d⁄dX ℚ F0) = 0 := by
        rw [coeff_X_pow_mul']
        simp
      have h1 : coeff 1 ((X : ℚ⟦X⟧) * F0) = 1 := by
        rw [coeff_succ_X_mul]
        simp [F0, f0]
      simp only [Nat.mul_zero, Nat.zero_add, map_sub, coeff_C_mul, h0, h1, coeff_derivative]
      simp [F0, f0]
      norm_num
    | succ j =>
      have hev1 : Even (2 * (j + 1) + 2) := ⟨j + 2, by omega⟩
      have hev2 : Even (2 * j + 2) := ⟨j + 1, by omega⟩
      have hstep : ((2 * (j + 1) + 2 : ℕ) : ℚ) * (Nat.choose (2 * (j + 1) + 2) (j + 2) : ℚ) =
          4 * ((2 * (j + 1) + 1 : ℕ) : ℚ) * (Nat.choose (2 * (j + 1)) (j + 1) : ℚ) := by
        exact_mod_cast central_choose_step (j + 1)
      have hcoeff : coeff (2 * (j + 1) + 1) (X ^ 2 * d⁄dX ℚ F0) =
          coeff (2 * j + 1) (d⁄dX ℚ F0) := by
        rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, coeff_X_pow_mul']
        simp
      have hcoeff2 : coeff (2 * (j + 1) + 1) (X * F0) = coeff (2 * j + 2) F0 := by
        rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega, coeff_succ_X_mul]
      simp only [map_sub, coeff_C_mul, hcoeff, hcoeff2, coeff_derivative]
      simp only [F0, coeff_mk, f0, show 2 * (j + 1) + 1 + 1 = 2 * (j + 1) + 2 by omega,
        show 2 * j + 1 + 1 = 2 * j + 2 by omega, hev1, hev2, ↓reduceIte,
        show (2 * (j + 1) + 2) / 2 = j + 2 by omega,
        show (2 * j + 2) / 2 = j + 1 by omega]
      rw [show 2 * j + 2 = 2 * (j + 1) by omega] at *
      push_cast at hstep ⊢
      linarith

private lemma F0_mul_S : F0 * S = 1 := by
  have hS2 : S ^ 2 = 1 - 4 * (X : ℚ⟦X⟧) ^ 2 := S_sq
  have hdS2 := congrArg (d⁄dX ℚ) hS2
  have hSdS : S * d⁄dX ℚ S = -4 * X := by
    simp [← map_ofNat C] at hdS2
    simp only [map_ofNat] at hdS2
    have h2 : (2 : ℚ⟦X⟧) * (S * d⁄dX ℚ S) = (2 : ℚ⟦X⟧) * (-4 * X) := by
      linear_combination hdS2
    exact mul_left_cancel₀
      (show (2 : ℚ⟦X⟧) ≠ 0 from fun z => by
        have := congrArg constantCoeff z
        simp [← map_ofNat C] at this) h2
  have hd : S * d⁄dX ℚ (F0 * S) = 0 := by
    rw [Derivation.leibniz]
    calc
      S * (F0 • d⁄dX ℚ S + S • d⁄dX ℚ F0)
          = F0 * (S * d⁄dX ℚ S) + S ^ 2 * d⁄dX ℚ F0 := by
            simp only [smul_eq_mul]; ring
      _ = F0 * (-4 * X) + (1 - 4 * X ^ 2) * d⁄dX ℚ F0 := by
            rw [hSdS, hS2]
      _ = 0 := by
            rw [F0_ode]; ring
  have hzero : d⁄dX ℚ (F0 * S) = 0 := by
    have hu : IsUnit S := by
      rw [PowerSeries.isUnit_iff_constantCoeff, S_constantCoeff]
      exact isUnit_one
    exact hu.mul_right_eq_zero.mp hd
  ext n
  cases n with
  | zero =>
    simp [F0, f0, S_constantCoeff]
  | succ k =>
    have hc := congrArg (coeff k) hzero
    rw [coeff_derivative, map_zero] at hc
    have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
    have h0 : coeff (k + 1) (F0 * S) = 0 := by
      rcases mul_eq_zero.mp hc with h | h
      · exact h
      · exact absurd h hne
    simpa using h0

private lemma two_mul_hseq_odd (m : ℕ) :
    2 * hseq (2 * m + 1) = 5 * hseq (2 * m) - (Nat.choose (2 * m) m : ℚ) := by
  unfold hseq
  rw [show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega]
  rw [Finset.sum_range_succ']
  have hsplit :
      ∑ k ∈ Finset.range m, (Nat.choose (2 * m + 1) (k + 1) : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * (k + 1)) =
      ∑ k ∈ Finset.range m, ((Nat.choose (2 * m) (k + 1) : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * (k + 1)) +
        (Nat.choose (2 * m) k : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * (k + 1))) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  rw [hsplit, Finset.sum_add_distrib]
  have hsum1 :
      2 * (∑ k ∈ Finset.range m, (Nat.choose (2 * m) (k + 1) : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * (k + 1)) +
        (Nat.choose (2 * m + 1) 0 : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * 0)) =
      4 * ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) k : ℚ) * (2 : ℚ) ^ (2 * m - 2 * k) := by
    rw [Finset.sum_range_succ' (fun k => (Nat.choose (2 * m) k : ℚ) * (2 : ℚ) ^ (2 * m - 2 * k)) m]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have he : 2 * m + 1 - 2 * (k + 1) = (2 * m - 2 * (k + 1)) + 1 := by omega
      rw [he, pow_succ]
      ring
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.mul_zero, Nat.sub_zero, pow_succ]
      ring
  have hsum2 :
      2 * ∑ k ∈ Finset.range m, (Nat.choose (2 * m) k : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * (k + 1)) =
      (∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) k : ℚ) * (2 : ℚ) ^ (2 * m - 2 * k)) -
        (Nat.choose (2 * m) m : ℚ) := by
    rw [Finset.sum_range_succ (fun k => (Nat.choose (2 * m) k : ℚ) * (2 : ℚ) ^ (2 * m - 2 * k)) m]
    rw [show 2 * m - 2 * m = 0 by omega, pow_zero, mul_one, add_sub_cancel_right]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have he : 2 * m - 2 * k = (2 * m + 1 - 2 * (k + 1)) + 1 := by omega
    rw [he, pow_succ]
    ring
  linarith

private lemma two_mul_hseq_even (m : ℕ) :
    2 * hseq (2 * m + 2) = 5 * hseq (2 * m + 1) + (Nat.choose (2 * m + 2) (m + 1) : ℚ) := by
  unfold hseq
  rw [show (2 * m + 2) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega]
  rw [Finset.sum_range_succ']
  have hsplit :
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (2 * m + 2) (k + 1) : ℚ) * (2 : ℚ) ^ (2 * m + 2 - 2 * (k + 1)) =
      ∑ k ∈ Finset.range (m + 1),
        ((Nat.choose (2 * m + 1) (k + 1) : ℚ) * (2 : ℚ) ^ (2 * m + 2 - 2 * (k + 1)) +
         (Nat.choose (2 * m + 1) k : ℚ) * (2 : ℚ) ^ (2 * m + 2 - 2 * (k + 1))) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  rw [hsplit, Finset.sum_add_distrib]
  have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
    have hs := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    rw [show 2 * m + 1 - m = m + 1 by omega] at hs
    exact hs.symm
  have hcent : (Nat.choose (2 * m + 2) (m + 1) : ℚ) = 2 * (Nat.choose (2 * m + 1) (m + 1) : ℚ) := by
    have hnat : Nat.choose (2 * m + 2) (m + 1) = 2 * Nat.choose (2 * m + 1) (m + 1) := by
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, hsym]
      omega
    exact_mod_cast hnat
  have hsum1 :
      2 * (∑ k ∈ Finset.range (m + 1),
            (Nat.choose (2 * m + 1) (k + 1) : ℚ) * (2 : ℚ) ^ (2 * m + 2 - 2 * (k + 1)) +
          (Nat.choose (2 * m + 2) 0 : ℚ) * (2 : ℚ) ^ (2 * m + 2 - 2 * 0)) =
      4 * (∑ k ∈ Finset.range (m + 1),
            (Nat.choose (2 * m + 1) k : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * k)) +
        (Nat.choose (2 * m + 2) (m + 1) : ℚ) := by
    rw [Finset.sum_range_succ (fun k =>
      (Nat.choose (2 * m + 1) (k + 1) : ℚ) * (2 : ℚ) ^ (2 * m + 2 - 2 * (k + 1))) m]
    rw [Finset.sum_range_succ' (fun k =>
      (Nat.choose (2 * m + 1) k : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * k)) m]
    have hmid :
        2 * ∑ k ∈ Finset.range m,
          (Nat.choose (2 * m + 1) (k + 1) : ℚ) * (2 : ℚ) ^ (2 * m + 2 - 2 * (k + 1)) =
        4 * ∑ k ∈ Finset.range m,
          (Nat.choose (2 * m + 1) (k + 1) : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * (k + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have he : 2 * m + 2 - 2 * (k + 1) = (2 * m + 1 - 2 * (k + 1)) + 1 := by omega
      rw [he, pow_succ]
      ring
    have hlast : (2 : ℚ) ^ (2 * m + 2 - 2 * (m + 1)) = 1 := by
      rw [show 2 * m + 2 - 2 * (m + 1) = 0 by omega, pow_zero]
    have hzero : 2 * ((Nat.choose (2 * m + 2) 0 : ℚ) * (2 : ℚ) ^ (2 * m + 2 - 2 * 0)) =
        4 * ((Nat.choose (2 * m + 1) 0 : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * 0)) := by
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.mul_zero, Nat.sub_zero, pow_succ]
      ring
    rw [hlast, mul_one]
    linarith
  have hsum2 :
      2 * ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (2 * m + 1) k : ℚ) * (2 : ℚ) ^ (2 * m + 2 - 2 * (k + 1)) =
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (2 * m + 1) k : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have he : 2 * m + 1 - 2 * k = (2 * m + 2 - 2 * (k + 1)) + 1 := by omega
    rw [he, pow_succ]
    ring
  linarith

private lemma H_eq : (2 - 5 * (X : ℚ⟦X⟧)) * H = (1 - X) * F0 + 1 := by
  have h2 : (2 : ℚ⟦X⟧) = C 2 := (map_ofNat (C (R := ℚ)) 2).symm
  have h5 : (5 : ℚ⟦X⟧) = C 5 := (map_ofNat (C (R := ℚ)) 5).symm
  have hl : (2 - 5 * (X : ℚ⟦X⟧)) * H = C 2 * H - C 5 * (X * H) := by
    rw [← h2, ← h5]; ring
  have hr : (1 - (X : ℚ⟦X⟧)) * F0 + 1 = F0 - X * F0 + 1 := by ring
  ext n
  rw [hl, hr]
  cases n with
  | zero =>
    simp [H, F0, hseq, f0]
    norm_num
  | succ k =>
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hodd : ¬ Even (m + m + 1) := by rw [Nat.even_iff]; omega
      have hev : Even (m + m) := ⟨m, rfl⟩
      have hs := two_mul_hseq_odd m
      rw [show 2 * m = m + m by omega] at hs
      simp [H, F0, f0, hodd, hev, show (m + m) / 2 = m by omega]
      linarith
    · have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
      have hodd : ¬ Even (2 * m + 1) := by rw [Nat.even_iff]; omega
      have hs := two_mul_hseq_even m
      simp [H, F0, f0, hev, hodd, show 2 * m + 1 + 1 = 2 * m + 2 by omega,
        show (2 * m + 2) / 2 = m + 1 by omega]
      linarith

private lemma two_mul_AInvCheb : 2 * AInvCheb = F0 + H := by
  have h2 : (2 : ℚ⟦X⟧) = C 2 := (map_ofNat (C (R := ℚ)) 2).symm
  ext n
  rw [h2]
  simp only [map_add, coeff_C_mul, AInvCheb, F0, H, coeff_mk]
  unfold aInvCheb hseq
  rw [Finset.mul_sum]
  have hb : ∀ m : ℕ, 2 * b m = (if m = 0 then (1 : ℚ) else 0) + (2 : ℚ) ^ m := by
    intro m
    cases m with
    | zero => simp [b]; norm_num
    | succ k => simp [b, pow_succ]; ring
  have hrew :
      ∑ k ∈ Finset.range (n / 2 + 1), 2 * ((Nat.choose n k : ℚ) * b (n - 2 * k)) =
      (∑ k ∈ Finset.range (n / 2 + 1),
        (Nat.choose n k : ℚ) * (if n - 2 * k = 0 then (1 : ℚ) else 0)) +
      (∑ k ∈ Finset.range (n / 2 + 1), (Nat.choose n k : ℚ) * (2 : ℚ) ^ (n - 2 * k)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [show 2 * ((Nat.choose n k : ℚ) * b (n - 2 * k)) =
      (Nat.choose n k : ℚ) * (2 * b (n - 2 * k)) by ring, hb]
    ring
  rw [hrew]
  congr 1
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    simp only [f0, hev, ↓reduceIte, show (m + m) / 2 = m by omega]
    rw [Finset.sum_eq_single m]
    · simp [show m + m - 2 * m = 0 by omega]
    · intro k hk hne
      rw [Finset.mem_range] at hk
      have hpos : m + m - 2 * k ≠ 0 := by omega
      simp [hpos]
    · intro hm
      exact absurd (Finset.mem_range.mpr (by omega)) hm
  · have hodd : ¬ Even (2 * m + 1) := by rw [Nat.even_iff]; omega
    simp only [f0, hodd, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    have hpos : 2 * m + 1 - 2 * k ≠ 0 := by omega
    simp [hpos]

private lemma AInvCheb_mul_denom :
    (4 - 2 * X - 20 * X ^ 2 : ℚ⟦X⟧) * AInvCheb = 1 + 2 * X + 3 * S := by
  have h1 : (2 * (2 - 5 * X) : ℚ⟦X⟧) * AInvCheb = (3 - 6 * X) * F0 + 1 := by
    calc
      (2 * (2 - 5 * X) : ℚ⟦X⟧) * AInvCheb
          = (2 - 5 * X) * (2 * AInvCheb) := by ring
      _ = (2 - 5 * X) * (F0 + H) := by rw [two_mul_AInvCheb]
      _ = (2 - 5 * X) * F0 + (2 - 5 * X) * H := by ring
      _ = (2 - 5 * X) * F0 + ((1 - X) * F0 + 1) := by rw [H_eq]
      _ = (3 - 6 * X) * F0 + 1 := by ring
  have h2 : (4 - 2 * X - 20 * X ^ 2 : ℚ⟦X⟧) * S * AInvCheb = S * (1 + 2 * X + 3 * S) := by
    calc
      (4 - 2 * X - 20 * X ^ 2 : ℚ⟦X⟧) * S * AInvCheb
          = (1 + 2 * X) * S * ((2 * (2 - 5 * X)) * AInvCheb) := by ring
      _ = (1 + 2 * X) * S * ((3 - 6 * X) * F0 + 1) := by rw [h1]
      _ = (1 + 2 * X) * (3 - 6 * X) * (F0 * S) + (1 + 2 * X) * S := by ring
      _ = (1 + 2 * X) * (3 - 6 * X) * 1 + (1 + 2 * X) * S := by rw [F0_mul_S]
      _ = 3 * (1 - 4 * X ^ 2) + (1 + 2 * X) * S := by ring
      _ = 3 * S ^ 2 + (1 + 2 * X) * S := by rw [S_sq, R]
      _ = S * (1 + 2 * X + 3 * S) := by ring
  calc
    (4 - 2 * X - 20 * X ^ 2 : ℚ⟦X⟧) * AInvCheb
        = F0 * ((4 - 2 * X - 20 * X ^ 2) * S * AInvCheb) := by
          rw [show F0 * ((4 - 2 * X - 20 * X ^ 2) * S * AInvCheb) =
            (F0 * S) * ((4 - 2 * X - 20 * X ^ 2) * AInvCheb) by ring, F0_mul_S, one_mul]
    _ = F0 * (S * (1 + 2 * X + 3 * S)) := by rw [h2]
    _ = (F0 * S) * (1 + 2 * X + 3 * S) := by ring
    _ = 1 + 2 * X + 3 * S := by rw [F0_mul_S, one_mul]

private lemma AInvCheb_eq_G :
    AInvCheb = (1 + 2 * X + (3) * S) * (4 - 2 * X - 20 * X ^ 2 : ℚ⟦X⟧)⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).2
    (by rw [mul_comm]; exact AInvCheb_mul_denom)

private lemma aInvCheb_eq_a (n : ℕ) : aInvCheb n = a n := by
  have h := congrArg (coeff n) AInvCheb_eq_G
  simpa [AInvCheb, a] using h

private lemma invCheb_rec : ∀ n : ℕ, 3 ≤ n →
    (2 * (n : ℚ)) * aInvCheb n + (-5 * (n : ℚ) + 4) * aInvCheb (n - 1)
      + (-8 * (n : ℚ) + 6) * aInvCheb (n - 2) + (20 * (n : ℚ) - 40) * aInvCheb (n - 3) = 0 := by
  intro n hn
  simp only [aInvCheb_eq_a]
  exact parent_rec n hn

private lemma base_gf : PowerSeries.mk b = (1 - X) * (1 - 2 * X : ℚ⟦X⟧)⁻¹ := by
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).2
  have h2 : (2 : ℚ⟦X⟧) = C 2 := (map_ofNat (C (R := ℚ)) 2).symm
  have hl : PowerSeries.mk b * (1 - 2 * X) = PowerSeries.mk b - C 2 * (X * PowerSeries.mk b) := by
    rw [← h2]; ring
  ext n
  rw [hl]
  cases n with
  | zero => simp [b]
  | succ k =>
    cases k with
    | zero => simp [b]; norm_num
    | succ j =>
      simp [b, coeff_X, pow_succ]
      ring

private lemma cheb_inv :
    ((1 - X ^ 2) * (1 + X ^ 2 : ℚ⟦X⟧)⁻¹) *
      AInvCheb.subst (X * (1 + X ^ 2 : ℚ⟦X⟧)⁻¹) =
        (1 - X) * (1 - 2 * X : ℚ⟦X⟧)⁻¹ := by
  set u : ℚ⟦X⟧ := X * (1 + X ^ 2 : ℚ⟦X⟧)⁻¹
  have hu : HasSubst u := .of_constantCoeff_zero' (by simp [u])
  have h1p : (1 + (X : ℚ⟦X⟧) ^ 2) * (1 + X ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hu_mul : (1 + (X : ℚ⟦X⟧) ^ 2) * u = X := by
    change (1 + X ^ 2) * (X * (1 + X ^ 2)⁻¹) = X
    rw [mul_left_comm, h1p, mul_one]
  have hSu_sq : (S.subst u) ^ 2 = ((1 - X ^ 2) * (1 + X ^ 2 : ℚ⟦X⟧)⁻¹) ^ 2 := by
    rw [← subst_pow hu, S_sq, R, ← coe_substAlgHom hu]
    simp only [map_sub, map_one, map_mul, map_ofNat, map_pow, substAlgHom_X]
    calc
      1 - 4 * u ^ 2
          = ((1 + X ^ 2) ^ 2 - 4 * ((1 + X ^ 2) * u) ^ 2) * ((1 + X ^ 2)⁻¹) ^ 2 := by
            have hsq : ((1 + (X : ℚ⟦X⟧) ^ 2) * (1 + X ^ 2)⁻¹) ^ 2 = 1 := by rw [h1p, one_pow]
            linear_combination -(1 - 4 * u ^ 2) * hsq
      _ = ((1 + X ^ 2) ^ 2 - 4 * X ^ 2) * ((1 + X ^ 2)⁻¹) ^ 2 := by rw [hu_mul]
      _ = ((1 - X ^ 2) * (1 + X ^ 2)⁻¹) ^ 2 := by ring
  have hSu : S.subst u = (1 - X ^ 2) * (1 + X ^ 2 : ℚ⟦X⟧)⁻¹ := by
    have hdiff : (S.subst u + (1 - X ^ 2) * (1 + X ^ 2)⁻¹) *
        (S.subst u - (1 - X ^ 2) * (1 + X ^ 2)⁻¹) = 0 := by
      linear_combination hSu_sq
    have hunit : IsUnit (S.subst u + (1 - X ^ 2) * (1 + X ^ 2 : ℚ⟦X⟧)⁻¹) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have hcs : constantCoeff (S.subst u) = 1 := by
        rw [constantCoeff_subst_eq (by simp [u]), S_constantCoeff]
      have hci : constantCoeff ((1 + (X : ℚ⟦X⟧) ^ 2)⁻¹) = 1 := by simp
      simp only [map_add, map_mul, map_sub, map_one, map_pow, constantCoeff_X, hcs, hci]
      norm_num
    have hzero : S.subst u - (1 - X ^ 2) * (1 + X ^ 2 : ℚ⟦X⟧)⁻¹ = 0 :=
      hunit.mul_left_cancel (by simpa [mul_zero] using hdiff)
    exact sub_eq_zero.mp hzero
  have hsub := congrArg (PowerSeries.substAlgHom hu) AInvCheb_mul_denom
  simp only [map_mul, map_sub, map_add, map_one, map_ofNat, map_pow, substAlgHom_X,
    coe_substAlgHom hu] at hsub
  rw [hSu] at hsub
  have hpoly :
      (2 * (1 + X) * (2 - X) : ℚ⟦X⟧) *
        ((1 - 2 * X) * ((1 - X ^ 2) * AInvCheb.subst u)) =
      (2 * (1 + X) * (2 - X) : ℚ⟦X⟧) * ((1 - X) * (1 + X ^ 2)) := by
    have h1 := congrArg (fun p => (1 - X) * (1 + X ^ 2) ^ 2 * p) hsub
    have h1' :
        (1 - X) * (4 * (1 + X ^ 2) ^ 2 - 2 * (1 + X ^ 2) * ((1 + X ^ 2) * u) -
          20 * ((1 + X ^ 2) * u) ^ 2) * AInvCheb.subst u =
        (1 - X) * ((1 + X ^ 2) ^ 2 + 2 * (1 + X ^ 2) * ((1 + X ^ 2) * u) +
          3 * (1 - X ^ 2) * (1 + X ^ 2) * ((1 + X ^ 2) * (1 + X ^ 2)⁻¹)) := by
      linear_combination h1
    rw [hu_mul, h1p] at h1'
    linear_combination h1'
  have hunit2 : IsUnit (2 * (1 + X) * (2 - X) : ℚ⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [← map_ofNat C]
  have hcancel :
      (1 - 2 * X : ℚ⟦X⟧) * ((1 - X ^ 2) * AInvCheb.subst u) = (1 - X) * (1 + X ^ 2) :=
    hunit2.mul_left_cancel hpoly
  have h12 : (1 - 2 * (X : ℚ⟦X⟧)) * (1 - 2 * X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat C])
  calc
    ((1 - X ^ 2) * (1 + X ^ 2 : ℚ⟦X⟧)⁻¹) * AInvCheb.subst u
        = ((1 - 2 * X) * (1 - 2 * X)⁻¹) * (1 + X ^ 2)⁻¹ *
            ((1 - X ^ 2) * AInvCheb.subst u) := by
          rw [h12, one_mul]; ring
    _ = (1 - 2 * X)⁻¹ * (1 + X ^ 2)⁻¹ *
          ((1 - 2 * X) * ((1 - X ^ 2) * AInvCheb.subst u)) := by ring
    _ = (1 - 2 * X)⁻¹ * (1 + X ^ 2)⁻¹ * ((1 - X) * (1 + X ^ 2)) := by rw [hcancel]
    _ = (1 - X) * (1 - 2 * X)⁻¹ * ((1 + X ^ 2) * (1 + X ^ 2)⁻¹) := by ring
    _ = (1 - X) * (1 - 2 * X)⁻¹ := by rw [h1p, mul_one]

private lemma gf_first :
    AInvCheb = S * (S - 6 * X + 3) * (2 * (2 - 5 * X) * (1 - 4 * X ^ 2) : ℚ⟦X⟧)⁻¹ := by
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).2
  have hunit : IsUnit (1 + 2 * X : ℚ⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [← map_ofNat C]
  apply hunit.mul_left_cancel
  calc
    (1 + 2 * X : ℚ⟦X⟧) * (AInvCheb * (2 * (2 - 5 * X) * (1 - 4 * X ^ 2)))
        = (1 - 4 * X ^ 2) * ((4 - 2 * X - 20 * X ^ 2) * AInvCheb) := by ring
    _ = (1 - 4 * X ^ 2) * (1 + 2 * X + 3 * S) := by rw [AInvCheb_mul_denom]
    _ = (1 + 2 * X) * ((1 - 4 * X ^ 2) + (3 - 6 * X) * S) := by ring
    _ = (1 + 2 * X) * (S ^ 2 + (3 - 6 * X) * S) := by rw [S_sq, R]
    _ = (1 + 2 * X) * (S * (S - 6 * X + 3)) := by ring

end A100098C2

theorem OMA.solution : type_of% @OMA.S_oeis_a100098_c2.main :=
  ⟨A100098C2.parent_rec, A100098C2.invCheb_rec, A100098C2.aInvCheb_eq_a,
    ⟨A100098C2.base_gf, A100098C2.cheb_inv⟩, A100098C2.gf_first⟩
