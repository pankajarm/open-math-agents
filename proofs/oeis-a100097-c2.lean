import OMAStatements.S_oeis_a100097_c2

/-!
Proof of OMA.S_oeis_a100097_c2.main.
Credit: @pankajarm (corrected edition oeis-a100097-c2); extending `oeis-a100097` by
@vivanpoddar (statement, PR 17435), @pattie7703 (first proof, PR 19500), @PrimordialAA,
and @mikkolaaks0 (current proof on main, PR 292477).
-/

namespace OMA.P_oeis_a100097_c2

open PowerSeries OMA.S_oeis_a100097_c2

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
  change constantCoeff
    ((substAlgHom hu) f - (substAlgHom hu) (algebraMap ℚ ℚ⟦X⟧ (constantCoeff f))) = 0 at h0
  rw [AlgHom.commutes, coe_substAlgHom hu] at h0
  change constantCoeff (f.subst u - C (constantCoeff f)) = 0 at h0
  simp only [map_sub, constantCoeff_C] at h0
  exact sub_eq_zero.mp h0

private lemma S_constantCoeff : constantCoeff S = 1 := by
  rw [S, constantCoeff_subst_eq (by simp [R])]
  simp [PowerSeries.binomialSeries]

private def f0 (n : ℕ) : ℚ :=
  if Even n then (Nat.choose n (n / 2) : ℚ) else 0

private noncomputable def F0 : PowerSeries ℚ :=
  PowerSeries.mk f0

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

private lemma pell_step2 (r : ℕ) :
    pell (r + 4) + pell r = 6 * pell (r + 2) := by
  have h1 : pell (r + 4) = 2 * pell (r + 3) + pell (r + 2) := rfl
  have h2 : pell (r + 3) = 2 * pell (r + 2) + pell (r + 1) := rfl
  have h3 : pell (r + 2) = 2 * pell (r + 1) + pell r := rfl
  omega

private lemma choose_add_two (n k : ℕ) :
    Nat.choose (n + 2) (k + 2) =
      Nat.choose n (k + 2) + 2 * Nat.choose n (k + 1) + Nat.choose n k := by
  rw [Nat.choose_succ_succ (n + 1) (k + 1), Nat.choose_succ_succ n k,
    Nat.choose_succ_succ n (k + 1)]
  ring

private lemma aInvCheb_step_even (m : ℕ) :
    aInvCheb (2 * m + 2) - 8 * aInvCheb (2 * m) = 2 * (Nat.choose (2 * m) m : ℚ) := by
  cases m with
  | zero =>
    simp [aInvCheb, Finset.sum_range_succ, pell]
  | succ r =>
    set m := r + 1 with hm
    have hlen1 : (2 * m + 2) / 2 + 1 = m + 2 := by omega
    have hlen0 : (2 * m) / 2 + 1 = m + 1 := by omega
    unfold aInvCheb
    rw [hlen1, hlen0]
    rw [Finset.sum_range_succ (fun k => (Nat.choose (2 * m + 2) k : ℚ) * (pell (2 * m + 2 - 2 * k) : ℚ)) (m + 1)]
    rw [show 2 * m + 2 - 2 * (m + 1) = 0 by omega, pell, Nat.cast_zero, mul_zero, add_zero]
    rw [Finset.sum_range_succ (fun k => (Nat.choose (2 * m) k : ℚ) * (pell (2 * m - 2 * k) : ℚ)) m]
    rw [show 2 * m - 2 * m = 0 by omega, pell, Nat.cast_zero, mul_zero, add_zero]
    rw [show m + 1 = r + 2 by omega]
    rw [Finset.sum_range_succ' (fun k => (Nat.choose (2 * m + 2) k : ℚ) * (pell (2 * m + 2 - 2 * k) : ℚ)) (r + 1)]
    rw [Finset.sum_range_succ' (fun k => (Nat.choose (2 * m + 2) (k + 1) : ℚ) * (pell (2 * m + 2 - 2 * (k + 1)) : ℚ)) r]
    have hsplit :
        ∑ k ∈ Finset.range r,
          (Nat.choose (2 * m + 2) (k + 2) : ℚ) * (pell (2 * m + 2 - 2 * (k + 2)) : ℚ) =
        ∑ k ∈ Finset.range r,
          ((Nat.choose (2 * m) (k + 2) : ℚ) * (pell (2 * m - 2 - 2 * k) : ℚ) +
            2 * ((Nat.choose (2 * m) (k + 1) : ℚ) * (pell (2 * m - 2 - 2 * k) : ℚ)) +
            (Nat.choose (2 * m) k : ℚ) * (pell (2 * m - 2 - 2 * k) : ℚ)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [choose_add_two, show 2 * m + 2 - 2 * (k + 2) = 2 * m - 2 - 2 * k by omega]
      push_cast
      ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hA :
        (∑ k ∈ Finset.range r, (Nat.choose (2 * m) (k + 2) : ℚ) * (pell (2 * m - 2 - 2 * k) : ℚ)) +
          (Nat.choose (2 * m) 1 : ℚ) * (pell (2 * m) : ℚ) +
          (Nat.choose (2 * m) 0 : ℚ) * (pell (2 * m + 2) : ℚ) =
        (∑ k ∈ Finset.range m, (Nat.choose (2 * m) k : ℚ) * (pell (2 * m + 2 - 2 * k) : ℚ)) +
          (Nat.choose (2 * m) m : ℚ) * 2 := by
      have h1 :
          ∑ k ∈ Finset.range (r + 2),
            (Nat.choose (2 * m) k : ℚ) * (pell (2 * m + 2 - 2 * k) : ℚ) =
          (∑ k ∈ Finset.range m, (Nat.choose (2 * m) k : ℚ) * (pell (2 * m + 2 - 2 * k) : ℚ)) +
            (Nat.choose (2 * m) m : ℚ) * 2 := by
        rw [show r + 2 = m + 1 by omega, Finset.sum_range_succ,
          show 2 * m + 2 - 2 * m = 2 by omega]
        norm_num [pell]
      rw [← h1]
      rw [Finset.sum_range_succ' _ (r + 1), Finset.sum_range_succ' _ r]
      have hcongr :
          ∑ k ∈ Finset.range r,
            (Nat.choose (2 * m) (k + 2) : ℚ) * (pell (2 * m + 2 - 2 * (k + 2)) : ℚ) =
          ∑ k ∈ Finset.range r,
            (Nat.choose (2 * m) (k + 2) : ℚ) * (pell (2 * m - 2 - 2 * k) : ℚ) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [show 2 * m + 2 - 2 * (k + 2) = 2 * m - 2 - 2 * k by omega]
      rw [hcongr]
      simp [show 2 * m + 2 - 2 * 1 = 2 * m by omega]
    have hB :
        (∑ k ∈ Finset.range r, (Nat.choose (2 * m) (k + 1) : ℚ) * (pell (2 * m - 2 - 2 * k) : ℚ)) +
          (Nat.choose (2 * m) 0 : ℚ) * (pell (2 * m) : ℚ) =
        ∑ k ∈ Finset.range m, (Nat.choose (2 * m) k : ℚ) * (pell (2 * m - 2 * k) : ℚ) := by
      rw [hm, Finset.sum_range_succ' _ r]
      simp only [Nat.mul_zero, Nat.sub_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [show 2 * (r + 1) - 2 - 2 * k = 2 * (r + 1) - 2 * (k + 1) by omega]
    have hC :
        ∑ k ∈ Finset.range r, (Nat.choose (2 * m) k : ℚ) * (pell (2 * m - 2 - 2 * k) : ℚ) =
        ∑ k ∈ Finset.range m, (Nat.choose (2 * m) k : ℚ) * (pell (2 * m - 2 - 2 * k) : ℚ) := by
      rw [hm, Finset.sum_range_succ]
      rw [show 2 * (r + 1) - 2 - 2 * r = 0 by omega, pell, Nat.cast_zero, mul_zero, add_zero]
    have hch1 : (Nat.choose (2 * m + 2) 1 : ℚ) = (Nat.choose (2 * m) 1 : ℚ) + 2 * (Nat.choose (2 * m) 0 : ℚ) := by
      simp [Nat.choose_one_right, Nat.choose_zero_right]
    have hch0 : (Nat.choose (2 * m + 2) 0 : ℚ) = (Nat.choose (2 * m) 0 : ℚ) := by simp
    have hcomb :
        (∑ k ∈ Finset.range m, (Nat.choose (2 * m) k : ℚ) * (pell (2 * m + 2 - 2 * k) : ℚ)) +
          2 * (∑ k ∈ Finset.range m, (Nat.choose (2 * m) k : ℚ) * (pell (2 * m - 2 * k) : ℚ)) +
          (∑ k ∈ Finset.range m, (Nat.choose (2 * m) k : ℚ) * (pell (2 * m - 2 - 2 * k) : ℚ)) =
        8 * ∑ k ∈ Finset.range m, (Nat.choose (2 * m) k : ℚ) * (pell (2 * m - 2 * k) : ℚ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have hp : (pell (2 * m + 2 - 2 * k) : ℚ) + (pell (2 * m - 2 - 2 * k) : ℚ) =
          6 * (pell (2 * m - 2 * k) : ℚ) := by
        have h := pell_step2 (2 * m - 2 - 2 * k)
        rw [show 2 * m - 2 - 2 * k + 4 = 2 * m + 2 - 2 * k by omega,
          show 2 * m - 2 - 2 * k + 2 = 2 * m - 2 * k by omega] at h
        exact_mod_cast h
      linear_combination (Nat.choose (2 * m) k : ℚ) * hp
    have hsub1 : 2 * m + 2 - 2 * (0 + 1) = 2 * m := by omega
    have hsub0 : 2 * m + 2 - 2 * 0 = 2 * m + 2 := by omega
    rw [hsub1, hsub0, hch1, hch0] at *
    linarith

private lemma aInvCheb_step_odd (m : ℕ) :
    aInvCheb (2 * m + 3) - 8 * aInvCheb (2 * m + 1) = 0 := by
  cases m with
  | zero =>
    simp [aInvCheb, Finset.sum_range_succ, pell]
    norm_num
  | succ r =>
    set m := r + 1 with hm
    have hlen1 : (2 * m + 3) / 2 + 1 = m + 2 := by omega
    have hlen0 : (2 * m + 1) / 2 + 1 = m + 1 := by omega
    unfold aInvCheb
    rw [hlen1, hlen0]
    rw [show m + 2 = r + 3 by omega]
    rw [Finset.sum_range_succ' (fun k => (Nat.choose (2 * m + 3) k : ℚ) * (pell (2 * m + 3 - 2 * k) : ℚ)) (r + 2)]
    rw [Finset.sum_range_succ' (fun k => (Nat.choose (2 * m + 3) (k + 1) : ℚ) * (pell (2 * m + 3 - 2 * (k + 1)) : ℚ)) (r + 1)]
    have hsplit :
        ∑ k ∈ Finset.range (r + 1),
          (Nat.choose (2 * m + 3) (k + 2) : ℚ) * (pell (2 * m + 3 - 2 * (k + 2)) : ℚ) =
        ∑ k ∈ Finset.range (r + 1),
          ((Nat.choose (2 * m + 1) (k + 2) : ℚ) * (pell (2 * m - 1 - 2 * k) : ℚ) +
            2 * ((Nat.choose (2 * m + 1) (k + 1) : ℚ) * (pell (2 * m - 1 - 2 * k) : ℚ)) +
            (Nat.choose (2 * m + 1) k : ℚ) * (pell (2 * m - 1 - 2 * k) : ℚ)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [choose_add_two, show 2 * m + 3 - 2 * (k + 2) = 2 * m - 1 - 2 * k by omega]
      push_cast
      ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hA :
        (∑ k ∈ Finset.range m, (Nat.choose (2 * m + 1) (k + 2) : ℚ) * (pell (2 * m - 1 - 2 * k) : ℚ)) +
          (Nat.choose (2 * m + 1) 1 : ℚ) * (pell (2 * m + 1) : ℚ) +
          (Nat.choose (2 * m + 1) 0 : ℚ) * (pell (2 * m + 3) : ℚ) =
        (∑ k ∈ Finset.range m, (Nat.choose (2 * m + 1) k : ℚ) * (pell (2 * m + 3 - 2 * k) : ℚ)) +
          (Nat.choose (2 * m + 1) m : ℚ) * 6 := by
      have h1 :
          ∑ k ∈ Finset.range (m + 2),
            (Nat.choose (2 * m + 1) k : ℚ) * (pell (2 * m + 3 - 2 * k) : ℚ) =
          (∑ k ∈ Finset.range m, (Nat.choose (2 * m + 1) k : ℚ) * (pell (2 * m + 3 - 2 * k) : ℚ)) +
            (Nat.choose (2 * m + 1) m : ℚ) * 6 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
          have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
          rwa [show 2 * m + 1 - m = m + 1 by omega] at this
        rw [hsymm, show 2 * m + 3 - 2 * (m + 1) = 1 by omega, show 2 * m + 3 - 2 * m = 3 by omega]
        norm_num [pell]
        ring
      rw [← h1, Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ m]
      have hcongr :
          ∑ k ∈ Finset.range m,
            (Nat.choose (2 * m + 1) (k + 2) : ℚ) * (pell (2 * m + 3 - 2 * (k + 2)) : ℚ) =
          ∑ k ∈ Finset.range m,
            (Nat.choose (2 * m + 1) (k + 2) : ℚ) * (pell (2 * m - 1 - 2 * k) : ℚ) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [show 2 * m + 3 - 2 * (k + 2) = 2 * m - 1 - 2 * k by omega]
      rw [hcongr]
      simp [show 2 * m + 3 - 2 * 1 = 2 * m + 1 by omega]
    have hB :
        (∑ k ∈ Finset.range m, (Nat.choose (2 * m + 1) (k + 1) : ℚ) * (pell (2 * m - 1 - 2 * k) : ℚ)) +
          (Nat.choose (2 * m + 1) 0 : ℚ) * (pell (2 * m + 1) : ℚ) =
        ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) k : ℚ) * (pell (2 * m + 1 - 2 * k) : ℚ) := by
      rw [Finset.sum_range_succ' _ m]
      simp only [Nat.mul_zero, Nat.sub_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [show 2 * m - 1 - 2 * k = 2 * m + 1 - 2 * (k + 1) by omega]
    have hch1 : (Nat.choose (2 * m + 3) 1 : ℚ) = (Nat.choose (2 * m + 1) 1 : ℚ) + 2 * (Nat.choose (2 * m + 1) 0 : ℚ) := by
      simp [Nat.choose_one_right, Nat.choose_zero_right]
      ring
    have hch0 : (Nat.choose (2 * m + 3) 0 : ℚ) = (Nat.choose (2 * m + 1) 0 : ℚ) := by simp
    have hcomb :
        (∑ k ∈ Finset.range m, (Nat.choose (2 * m + 1) k : ℚ) * (pell (2 * m + 3 - 2 * k) : ℚ)) +
          2 * (∑ k ∈ Finset.range m, (Nat.choose (2 * m + 1) k : ℚ) * (pell (2 * m + 1 - 2 * k) : ℚ)) +
          (∑ k ∈ Finset.range m, (Nat.choose (2 * m + 1) k : ℚ) * (pell (2 * m - 1 - 2 * k) : ℚ)) =
        8 * ∑ k ∈ Finset.range m, (Nat.choose (2 * m + 1) k : ℚ) * (pell (2 * m + 1 - 2 * k) : ℚ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have hp : (pell (2 * m + 3 - 2 * k) : ℚ) + (pell (2 * m - 1 - 2 * k) : ℚ) =
          6 * (pell (2 * m + 1 - 2 * k) : ℚ) := by
        have h := pell_step2 (2 * m - 1 - 2 * k)
        rw [show 2 * m - 1 - 2 * k + 4 = 2 * m + 3 - 2 * k by omega,
          show 2 * m - 1 - 2 * k + 2 = 2 * m + 1 - 2 * k by omega] at h
        exact_mod_cast h
      linear_combination (Nat.choose (2 * m + 1) k : ℚ) * hp
    have hS0 :
        ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) k : ℚ) * (pell (2 * m + 1 - 2 * k) : ℚ) =
        (∑ k ∈ Finset.range m, (Nat.choose (2 * m + 1) k : ℚ) * (pell (2 * m + 1 - 2 * k) : ℚ)) +
          (Nat.choose (2 * m + 1) m : ℚ) := by
      rw [Finset.sum_range_succ, show 2 * m + 1 - 2 * m = 1 by omega, pell]
      norm_num
    have hsub1 : 2 * m + 3 - 2 * (0 + 1) = 2 * m + 1 := by omega
    have hsub0 : 2 * m + 3 - 2 * 0 = 2 * m + 3 := by omega
    rw [← hm] at *
    rw [hsub1, hsub0, hch1, hch0] at *
    linarith

private lemma aInvCheb_step (n : ℕ) :
    aInvCheb (n + 2) - 8 * aInvCheb n = 2 * f0 n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    rw [f0, if_pos hev, show m + m = 2 * m by omega, show (2 * m) / 2 = m by omega]
    exact aInvCheb_step_even m
  · have hodd : ¬ Even (2 * m + 1) := by rw [Nat.even_iff]; omega
    rw [f0, if_neg hodd, mul_zero]
    exact aInvCheb_step_odd m

private lemma odd_closed (m : ℕ) : aInvCheb (2 * m + 1) = (8 : ℚ) ^ m := by
  induction m with
  | zero =>
    simp [aInvCheb, pell]
  | succ m ih =>
    have h := aInvCheb_step_odd m
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, pow_succ]
    linarith

private lemma kotesovec_rec (n : ℕ) (hn : 4 ≤ n) :
    ((n : ℚ) - 2) * aInvCheb n =
      4 * (3 * (n : ℚ) - 7) * aInvCheb (n - 2) - 32 * ((n : ℚ) - 3) * aInvCheb (n - 4) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have h1 := aInvCheb_step_even (k + 1)
    have h2 := aInvCheb_step_even k
    have hc : ((2 * k + 2 : ℕ) : ℚ) * (Nat.choose (2 * k + 2) (k + 1) : ℚ) =
        4 * ((2 * k + 1 : ℕ) : ℚ) * (Nat.choose (2 * k) k : ℚ) := by
      exact_mod_cast central_choose_step k
    rw [show k + 2 + (k + 2) = 2 * (k + 1) + 2 by omega,
      show 2 * (k + 1) + 2 - 2 = 2 * k + 2 by omega,
      show 2 * (k + 1) + 2 - 4 = 2 * k by omega]
    rw [show 2 * (k + 1) = 2 * k + 2 by omega] at h1
    push_cast at hc ⊢
    linear_combination 2 * hc + (2 * (k : ℚ) + 2) * h1 - 4 * (2 * (k : ℚ) + 1) * h2
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have h1 := aInvCheb_step_odd (k + 1)
    have h2 := aInvCheb_step_odd k
    rw [show 2 * (k + 2) + 1 = 2 * (k + 1) + 3 by omega,
      show 2 * (k + 1) + 3 - 2 = 2 * k + 3 by omega,
      show 2 * (k + 1) + 3 - 4 = 2 * k + 1 by omega]
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] at h1
    push_cast
    linear_combination (2 * (k : ℚ) + 3) * h1 - 4 * (2 * (k : ℚ) + 2) * h2

private lemma invCheb_rec (n : ℕ) (hn : 5 ≤ n) :
    (-(n : ℚ) + 2) * aInvCheb n + (-(n : ℚ) + 3) * aInvCheb (n - 1)
      + (12 * (n : ℚ) - 28) * aInvCheb (n - 2) + (12 * (n : ℚ) - 40) * aInvCheb (n - 3)
      + (-32 * (n : ℚ) + 96) * aInvCheb (n - 4)
      + (-32 * (n : ℚ) + 128) * aInvCheb (n - 5) = 0 := by
  have h1 := kotesovec_rec n (by omega)
  have h2 := kotesovec_rec (n - 1) (by omega)
  have hcast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hcast, show n - 1 - 2 = n - 3 by omega, show n - 1 - 4 = n - 5 by omega] at h2
  linarith

private lemma AInvCheb_step_series :
    (1 - 8 * (X : ℚ⟦X⟧) ^ 2) * AInvCheb = X + 2 * X ^ 2 * F0 := by
  have h8 : (8 : ℚ⟦X⟧) = C 8 := (map_ofNat (C (R := ℚ)) 8).symm
  have h2 : (2 : ℚ⟦X⟧) = C 2 := (map_ofNat (C (R := ℚ)) 2).symm
  have hl : (1 - 8 * (X : ℚ⟦X⟧) ^ 2) * AInvCheb = AInvCheb - C 8 * (X ^ 2 * AInvCheb) := by
    rw [← h8]; ring
  have hr : (X : ℚ⟦X⟧) + 2 * X ^ 2 * F0 = X + C 2 * (X ^ 2 * F0) := by
    rw [← h2]; ring
  rw [hl, hr]
  ext n
  rcases n with _ | _ | n
  · simp [AInvCheb, aInvCheb, pell]
  · simp [AInvCheb, aInvCheb, pell, coeff_X_pow_mul']
  · simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_X]
    have h2le : 2 ≤ n + 2 := by omega
    have hne : n + 2 ≠ 1 := by omega
    simp only [h2le, hne, ↓reduceIte, show n + 2 - 2 = n by omega, AInvCheb, F0, coeff_mk, zero_add]
    exact aInvCheb_step n

private lemma AInvCheb_mul_denom :
    (1 - 12 * (X : ℚ⟦X⟧) ^ 2 + 32 * X ^ 4) * AInvCheb = X - 4 * X ^ 3 + 2 * X ^ 2 * S := by
  have hFS : F0 * (1 - 4 * (X : ℚ⟦X⟧) ^ 2) = S := by
    calc
      F0 * (1 - 4 * X ^ 2) = F0 * S ^ 2 := by rw [S_sq, R]
      _ = (F0 * S) * S := by ring
      _ = S := by rw [F0_mul_S, one_mul]
  calc
    (1 - 12 * X ^ 2 + 32 * X ^ 4) * AInvCheb
        = (1 - 4 * X ^ 2) * ((1 - 8 * X ^ 2) * AInvCheb) := by ring
    _ = (1 - 4 * X ^ 2) * (X + 2 * X ^ 2 * F0) := by rw [AInvCheb_step_series]
    _ = X - 4 * X ^ 3 + 2 * X ^ 2 * (F0 * (1 - 4 * X ^ 2)) := by ring
    _ = X - 4 * X ^ 3 + 2 * X ^ 2 * S := by rw [hFS]

private lemma AInvCheb_eq_parent :
    AInvCheb =
      (X - 4 * X ^ 3 + (2 * X ^ 2) * S) * (1 - 12 * X ^ 2 + 32 * X ^ 4 : ℚ⟦X⟧)⁻¹ := by
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).2
  rw [mul_comm]
  exact AInvCheb_mul_denom

private lemma aInvCheb_eq_a (n : ℕ) : aInvCheb n = a n := by
  have h := congrArg (coeff n) AInvCheb_eq_parent
  simpa [AInvCheb, a] using h

private lemma parent_rec (n : ℕ) (hn : 5 ≤ n) :
    (-(n : ℚ) + 2) * a n + (-(n : ℚ) + 3) * a (n - 1) + (12 * (n : ℚ) - 28) * a (n - 2)
      + (12 * (n : ℚ) - 40) * a (n - 3) + (-32 * (n : ℚ) + 96) * a (n - 4)
      + (-32 * (n : ℚ) + 128) * a (n - 5) = 0 := by
  simpa [aInvCheb_eq_a] using invCheb_rec n hn

private lemma pell_gf :
    PowerSeries.mk (fun n => (pell n : ℚ)) = X * (1 - 2 * X - X ^ 2 : ℚ⟦X⟧)⁻¹ := by
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).2
  set P : ℚ⟦X⟧ := PowerSeries.mk fun n => (pell n : ℚ)
  have h2 : (2 : ℚ⟦X⟧) = C 2 := (map_ofNat (C (R := ℚ)) 2).symm
  have hl : P * (1 - 2 * X - X ^ 2) = P - C 2 * (X * P) - X ^ 2 * P := by
    rw [← h2]; ring
  rw [hl]
  ext n
  rcases n with _ | _ | n
  · simp [P, pell]
  · simp [P, pell, coeff_X_pow_mul', coeff_succ_X_mul]
  · simp only [map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul', coeff_X]
    have h2le : 2 ≤ n + 2 := by omega
    have hne : n + 2 ≠ 1 := by omega
    simp only [h2le, hne, ↓reduceIte, show n + 2 - 2 = n by omega, P, coeff_mk]
    have hp : pell (n + 2) = 2 * pell (n + 1) + pell n := rfl
    have hpq : (pell (n + 2) : ℚ) = 2 * (pell (n + 1) : ℚ) + (pell n : ℚ) := by exact_mod_cast hp
    linarith

private lemma cheb_inv :
    ((1 - X ^ 2) * (1 + X ^ 2 : ℚ⟦X⟧)⁻¹) *
      AInvCheb.subst (X * (1 + X ^ 2 : ℚ⟦X⟧)⁻¹) =
        X * (1 - 2 * X - X ^ 2 : ℚ⟦X⟧)⁻¹ := by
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
      ((1 - X ^ 2) * (1 + 2 * X - X ^ 2) : ℚ⟦X⟧) *
        ((1 - 2 * X - X ^ 2) * ((1 - X ^ 2) * AInvCheb.subst u)) =
      ((1 - X ^ 2) * (1 + 2 * X - X ^ 2) : ℚ⟦X⟧) * (X * (1 + X ^ 2)) := by
    have h1 := congrArg (fun p => (1 + X ^ 2) ^ 4 * p) hsub
    have h1' :
        ((1 + X ^ 2) ^ 4 - 12 * ((1 + X ^ 2) * u) ^ 2 * (1 + X ^ 2) ^ 2 +
          32 * ((1 + X ^ 2) * u) ^ 4) * AInvCheb.subst u =
        ((1 + X ^ 2) * u) * (1 + X ^ 2) ^ 3 - 4 * ((1 + X ^ 2) * u) ^ 3 * (1 + X ^ 2) +
          2 * ((1 + X ^ 2) * u) ^ 2 * (1 - X ^ 2) * (1 + X ^ 2) *
            ((1 + X ^ 2) * (1 + X ^ 2)⁻¹) := by
      linear_combination h1
    rw [hu_mul, h1p] at h1'
    linear_combination h1'
  have hunit2 : IsUnit ((1 - X ^ 2) * (1 + 2 * X - X ^ 2) : ℚ⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [← map_ofNat C]
  have hcancel :
      (1 - 2 * X - X ^ 2 : ℚ⟦X⟧) * ((1 - X ^ 2) * AInvCheb.subst u) = X * (1 + X ^ 2) :=
    hunit2.mul_left_cancel hpoly
  have h12 : (1 - 2 * (X : ℚ⟦X⟧) - X ^ 2) * (1 - 2 * X - X ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat C])
  calc
    ((1 - X ^ 2) * (1 + X ^ 2 : ℚ⟦X⟧)⁻¹) * AInvCheb.subst u
        = ((1 - 2 * X - X ^ 2) * (1 - 2 * X - X ^ 2)⁻¹) * (1 + X ^ 2)⁻¹ *
            ((1 - X ^ 2) * AInvCheb.subst u) := by
          rw [h12, one_mul]; ring
    _ = (1 - 2 * X - X ^ 2)⁻¹ * (1 + X ^ 2)⁻¹ *
          ((1 - 2 * X - X ^ 2) * ((1 - X ^ 2) * AInvCheb.subst u)) := by ring
    _ = (1 - 2 * X - X ^ 2)⁻¹ * (1 + X ^ 2)⁻¹ * (X * (1 + X ^ 2)) := by rw [hcancel]
    _ = X * (1 - 2 * X - X ^ 2)⁻¹ * ((1 + X ^ 2) * (1 + X ^ 2)⁻¹) := by ring
    _ = X * (1 - 2 * X - X ^ 2)⁻¹ := by rw [h1p, mul_one]

private lemma gf_first :
    AInvCheb = X * S * (S + 2 * X) * ((1 - 4 * X ^ 2) * (1 - 8 * X ^ 2) : ℚ⟦X⟧)⁻¹ := by
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).2
  calc
    AInvCheb * ((1 - 4 * X ^ 2) * (1 - 8 * X ^ 2))
        = (1 - 12 * X ^ 2 + 32 * X ^ 4) * AInvCheb := by ring
    _ = X - 4 * X ^ 3 + 2 * X ^ 2 * S := AInvCheb_mul_denom
    _ = X * (1 - 4 * X ^ 2) + 2 * X ^ 2 * S := by ring
    _ = X * S ^ 2 + 2 * X ^ 2 * S := by rw [S_sq, R]
    _ = X * S * (S + 2 * X) := by ring

end OMA.P_oeis_a100097_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a100097_c2.main :=
  ⟨OMA.P_oeis_a100097_c2.parent_rec, OMA.P_oeis_a100097_c2.invCheb_rec,
    OMA.P_oeis_a100097_c2.aInvCheb_eq_a,
    ⟨OMA.P_oeis_a100097_c2.pell_gf, OMA.P_oeis_a100097_c2.cheb_inv⟩,
    OMA.P_oeis_a100097_c2.gf_first, OMA.P_oeis_a100097_c2.kotesovec_rec,
    OMA.P_oeis_a100097_c2.odd_closed⟩
