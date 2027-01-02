import OMAStatements.S_oeis_a395833_c2
import Mathlib

-- Problem: A395833 (c2 edition): the sequence defined by the parent's recurrence has the g.f.
-- property of the name, and is the only integer sequence with it and a(0) = a(1) = 1.
-- Conjunct (i) and its proof (the lemmas dvd_mul_coeff_pow ... part2, now `parent_main`) are
-- reused unchanged from @Volkopat's merged proof of oeis-a395833 (PR #26692), in a renamed namespace.
-- Conjuncts (ii) and (iii): a truncation argument (congruences modulo X^m of inverses and powers)
-- and Mathlib's coefficient formula for `PowerSeries.subst`.

namespace A395833c2Proof
open OMA.S_oeis_a395833_c2 PowerSeries

private lemma dvd_mul_coeff_pow (B : PowerSeries ℤ) {e m : ℕ} (hm : 1 ≤ m) :
    (e : ℤ) ∣ (m : ℤ) * coeff m (B ^ e) := by
  have hd := congrArg (coeff (m - 1)) ((derivative ℤ).leibniz_pow B e)
  rw [coeff_derivative, show m - 1 + 1 = m by omega, map_nsmul, nsmul_eq_mul] at hd
  rw [show ((m - 1 : ℕ) : ℤ) + 1 = m by omega, mul_comm] at hd
  exact ⟨coeff (m - 1) (B ^ (e - 1) • derivative ℤ B), hd⟩

private lemma dvd_mul_of_odd_sub {n k : ℕ} {a C : ℤ} (hk : 1 ≤ k) (hkn : k < n)
    (ha : ((2 * k - 1 : ℕ) : ℤ) ∣ a)
    (hC : ((2 * n - 1 : ℕ) : ℤ) ∣ ((n - k : ℕ) : ℤ) * C) :
    ((2 * n - 1 : ℕ) : ℤ) ∣ a * C := by
  set M := 2 * n - 1; set m := n - k; set d := Nat.gcd M m
  have hd : 0 < d := Nat.gcd_pos_of_pos_right M (by omega)
  have hMd := Nat.gcd_dvd_left M m; have hmd := Nat.gcd_dvd_right M m
  have hM : M = d * (M / d) := (Nat.mul_div_cancel' hMd).symm
  have hm : m = d * (m / d) := (Nat.mul_div_cancel' hmd).symm
  have hd_a : (d : ℤ) ∣ a := (Int.ofNat_dvd.mpr <| by
    rw [show 2 * k - 1 = M - 2 * m by omega]
    exact Nat.dvd_sub hMd (dvd_mul_of_dvd_right hmd 2)).trans ha
  have hM'_C : ((M / d : ℕ) : ℤ) ∣ C := by
    refine (Nat.isCoprime_iff_coprime.mpr (Nat.coprime_div_gcd_div_gcd hd)).dvd_of_dvd_mul_left ?_
    obtain ⟨q, hq⟩ := hC
    rw [hM, hm, Nat.cast_mul, Nat.cast_mul] at hq
    exact ⟨q, mul_left_cancel₀ (by positivity : (d : ℤ) ≠ 0) (by linarith)⟩
  rw [hM, Nat.cast_mul]; exact mul_dvd_mul hd_a hM'_C

private def invP (d : ℕ) : PowerSeries (ZMod 3) :=
  mk fun r => (-1 : ZMod 3) ^ r * ((Nat.choose (d + r) r : ℕ) : ZMod 3)

private lemma one_add_X_pow_mul_invP (d : ℕ) :
    (1 + (X : PowerSeries (ZMod 3))) ^ (d + 1) * invP d = 1 := by
  induction d with
  | zero =>
    ext n; rw [pow_one, add_mul, one_mul, map_add]
    cases n with
    | zero => simp [invP, coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [← pow_one (X : PowerSeries (ZMod 3)), coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel]
      simp only [invP, coeff_mk, coeff_one, show n + 1 ≠ 0 by omega, ↓reduceIte, zero_add,
        Nat.choose_self, Nat.cast_one, mul_one, pow_succ]; ring
  | succ d ih =>
    have hstep : (1 + (X : PowerSeries (ZMod 3))) * invP (d + 1) = invP d := by
      ext n; rw [add_mul, one_mul, map_add]
      cases n with
      | zero => simp [invP, coeff_zero_eq_constantCoeff]
      | succ n =>
        rw [← pow_one (X : PowerSeries (ZMod 3)), coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel]
        simp only [invP, coeff_mk]
        have hch : Nat.choose (d + 1 + (n + 1)) (n + 1) =
            Nat.choose (d + (n + 1)) (n + 1) + Nat.choose (d + 1 + n) n := by
          rw [show d + 1 + (n + 1) = (d + 1 + n) + 1 by omega, Nat.choose_succ_succ,
            show d + 1 + n = d + (n + 1) by omega]; ring
        rw [hch]; push_cast; rw [pow_succ]; ring
    calc (1 + X) ^ (d + 2) * invP (d + 1)
        = (1 + X) ^ (d + 1) * ((1 + X) * invP (d + 1)) := by ring
      _ = 1 := by rw [hstep, ih]

private lemma part1 : ∀ n : ℕ, 1 ≤ n → ((2 * n - 1 : ℕ) : ℤ) ∣ A395833 n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp [A395833]
    | r + 2 =>
      conv_rhs => unfold A395833
      rw [dvd_neg]
      refine Finset.dvd_sum fun k _ => dvd_mul_of_odd_sub (by omega) (by omega)
        (ih (k.1 + 1) (by omega) (by omega)) ?_
      have hC := dvd_mul_coeff_pow (Ring.inverse (mk fun j => if _ : j < r + 2 then A395833 j else 0))
        (e := (2 * (r + 2) - 1) * (k.1 + 1)) (m := r + 1 - k.1) (by omega)
      rw [show r + 2 - (k.1 + 1) = r + 1 - k.1 by omega]
      exact dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) hC

private lemma part2 : ∀ n : ℕ, 2 ≤ n → (3 : ℤ) ∣ A395833 n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => omega
    | r + 2 =>
      conv_rhs => unfold A395833
      rw [dvd_neg]
      set Atrunc : PowerSeries ℤ := mk fun j => if _ : j < r + 2 then A395833 j else 0
      set B : PowerSeries ℤ := Ring.inverse Atrunc
      change ((3 : ℕ) : ℤ) ∣ _
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (r + 1))]
      · simp only [Nat.zero_add, Nat.sub_zero, mul_one, A395833, Int.cast_one, one_mul]
        let φ := PowerSeries.map (Int.castRingHom (ZMod 3))
        have hA3 : φ Atrunc = 1 + (X : PowerSeries (ZMod 3)) := by
          ext j; rw [coeff_map, map_add, coeff_one, coeff_X]; simp only [Atrunc, coeff_mk]
          match j with
          | 0 => simp [A395833]
          | 1 => simp [A395833]
          | j + 2 =>
            simp only [show j + 2 ≠ 0 by omega, show j + 2 ≠ 1 by omega, ↓reduceIte, add_zero]
            split_ifs with hlt
            · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (ih (j + 2) hlt (by omega))
            · simp
        have hAB : (1 + (X : PowerSeries (ZMod 3))) * φ B = 1 := by
          have hu : IsUnit Atrunc := isUnit_iff_constantCoeff.mpr (by rw [← coeff_zero_eq_constantCoeff]; simp [Atrunc, A395833])
          simpa [map_mul, map_one, hA3] using congrArg φ (Ring.mul_inverse_cancel Atrunc hu)
        have hpow : φ (B ^ (2 * (r + 2) - 1)) = invP (2 * (r + 2) - 2) := by
          have h1 : (1 + (X : PowerSeries (ZMod 3))) ^ (2 * (r + 2) - 1) * φ (B ^ (2 * (r + 2) - 1)) = 1 := by
            rw [map_pow, ← mul_pow, hAB, one_pow]
          have h2 := one_add_X_pow_mul_invP (2 * (r + 2) - 2)
          rw [show 2 * (r + 2) - 2 + 1 = 2 * (r + 2) - 1 by omega] at h2
          calc φ (B ^ (2 * (r + 2) - 1))
              = (invP (2 * (r + 2) - 2) * (1 + X) ^ (2 * (r + 2) - 1)) * φ (B ^ (2 * (r + 2) - 1)) := by
                rw [mul_comm (invP _), h2, one_mul]
            _ = invP (2 * (r + 2) - 2) * ((1 + X) ^ (2 * (r + 2) - 1) * φ (B ^ (2 * (r + 2) - 1))) := by ring
            _ = invP (2 * (r + 2) - 2) := by rw [h1, mul_one]
        have hc := congrArg (coeff (r + 1)) hpow
        rw [coeff_map] at hc
        change (Int.castRingHom (ZMod 3)) (coeff (r + 1) (B ^ (2 * (r + 2) - 1))) = 0
        rw [hc]; simp only [invP, coeff_mk, show 2 * (r + 2) - 2 + (r + 1) = 3 * (r + 1) by omega]
        have h3 : 3 ∣ Nat.choose (3 * (r + 1)) (r + 1) := by
          have h := Nat.add_one_mul_choose_eq (3 * (r + 1) - 1) r
          rw [show 3 * (r + 1) - 1 + 1 = 3 * (r + 1) by omega] at h
          exact ⟨Nat.choose (3 * (r + 1) - 1) r, Nat.eq_of_mul_eq_mul_left (by omega : 0 < r + 1) (by linarith)⟩
        rw [(ZMod.natCast_eq_zero_iff _ 3).mpr h3, mul_zero]
      · intro k _ hk0
        have hne : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
        rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (ih (k.1 + 1) (by omega) (by omega)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h

theorem parent_main : (∀ n : ℕ, 1 ≤ n → ((2 * n - 1 : ℕ) : ℤ) ∣ A395833 n) ∧
    (∀ n : ℕ, 2 ≤ n → (3 : ℤ) ∣ A395833 n) := ⟨part1, part2⟩

/-! Conjuncts (ii) and (iii). -/

lemma inv_mul (F : PowerSeries ℤ) (h : constantCoeff F = 1) : F * Ring.inverse F = 1 :=
  Ring.mul_inverse_cancel F (isUnit_iff_constantCoeff.mpr (by rw [h]; exact isUnit_one))

lemma cc_inv (F : PowerSeries ℤ) (h : constantCoeff F = 1) : constantCoeff (Ring.inverse F) = 1 := by
  have := congrArg constantCoeff (inv_mul F h)
  rwa [map_mul, h, one_mul, map_one] at this

lemma inv_congr {F G : PowerSeries ℤ} (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) {m : ℕ}
    (h : (X : PowerSeries ℤ) ^ m ∣ F - G) : (X : PowerSeries ℤ) ^ m ∣ Ring.inverse F - Ring.inverse G := by
  have h1 := inv_mul F hF
  have h2 := inv_mul G hG
  have e : Ring.inverse F - Ring.inverse G = Ring.inverse F * Ring.inverse G * -(F - G) := by
    linear_combination (-Ring.inverse F) * h2 + Ring.inverse G * h1
  rw [e]
  exact Dvd.dvd.mul_left (dvd_neg.mpr h) _

lemma pow_congr {P Q : PowerSeries ℤ} {m : ℕ} (h : (X : PowerSeries ℤ) ^ m ∣ P - Q) (e : ℕ) :
    (X : PowerSeries ℤ) ^ m ∣ P ^ e - Q ^ e :=
  h.trans (sub_dvd_pow_sub_pow P Q e)

lemma coeff_congr {P Q : PowerSeries ℤ} {m : ℕ} (h : (X : PowerSeries ℤ) ^ m ∣ P - Q) {j : ℕ}
    (hj : j < m) : coeff j P = coeff j Q := by
  have := X_pow_dvd_iff.mp h j hj
  rwa [map_sub, sub_eq_zero] at this

lemma coeff_subst_formula (F : PowerSeries ℤ) (hF : constantCoeff F = 1) (N e : ℕ) (hN : 1 ≤ N) :
    coeff N (F.subst (X * Ring.inverse F ^ e)) =
      coeff N F + ∑ d ∈ Finset.Ico 1 N, coeff d F * coeff (N - d) (Ring.inverse F ^ (e * d)) := by
  have hs : HasSubst (X * Ring.inverse F ^ e) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [coeff_subst' hs]
  have key : ∀ d, coeff d F • coeff N ((X * Ring.inverse F ^ e) ^ d) =
      if d ≤ N then coeff d F * coeff (N - d) (Ring.inverse F ^ (e * d)) else 0 := by
    intro d
    rw [mul_pow, ← pow_mul, smul_eq_mul, coeff_X_pow_mul']
    split_ifs <;> simp
  simp_rw [key]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (N + 1))]
  · rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have c0 : coeff (N - N) (Ring.inverse F ^ (e * N)) = 1 := by
      rw [Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_pow, cc_inv F hF, one_pow]
    have cz : coeff N (Ring.inverse F ^ (e * 0)) = 0 := by
      rw [mul_zero, pow_zero, coeff_one, if_neg (by omega)]
    rw [c0, Nat.sub_zero, cz, mul_zero, zero_add, mul_one, add_comm, if_pos le_rfl, ite_self, zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mem_Ico] at hd
    rw [if_pos (by omega)]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    exact hd (if_neg (by omega))

lemma a0 : A395833 0 = 1 := by rw [A395833]
lemma a1 : A395833 1 = 1 := by rw [A395833]

lemma cc_gf : constantCoeff gf = 1 := by
  rw [gf, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, a0]

lemma exist (n : ℕ) (hn : 1 < n) :
    coeff n (gf.subst (X * Ring.inverse gf ^ (2 * n - 1))) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [coeff_subst_formula gf cc_gf _ _ (by omega)]
  set At : PowerSeries ℤ := PowerSeries.mk fun j => if _ : j < n + 2 then A395833 j else 0 with hAt
  have ccAt : constantCoeff At = 1 := by
    rw [hAt, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, dif_pos (by omega), a0]
  have hd : (X : PowerSeries ℤ) ^ (n + 2) ∣ gf - At := by
    rw [X_pow_dvd_iff]
    intro j hj
    rw [map_sub, gf, hAt, coeff_mk, coeff_mk, dif_pos hj, sub_self]
  have hI := inv_congr cc_gf ccAt hd
  have hval : coeff (n + 2) gf = -(∑ k : Fin (n + 1),
      A395833 (k.1 + 1) * coeff (n + 1 - k.1) (Ring.inverse At ^ ((2 * (n + 2) - 1) * (k.1 + 1)))) := by
    rw [gf, coeff_mk, A395833]
  rw [hval, Fin.sum_univ_eq_sum_range (fun k => A395833 (k + 1) *
      coeff (n + 1 - k) (Ring.inverse At ^ ((2 * (n + 2) - 1) * (k + 1)))) (n + 1),
    Finset.sum_Ico_eq_sum_range, show n + 2 - 1 = n + 1 by omega, neg_add_eq_zero]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [gf, coeff_mk, ← gf, add_comm 1 k, show n + 2 - (k + 1) = n + 1 - k by omega]
  congr 1
  exact (coeff_congr (pow_congr hI _) (by omega)).symm

lemma uniq (b : ℕ → ℤ) (h0 : b 0 = 1) (h1 : b 1 = 1)
    (hb : ∀ n : ℕ, 1 < n → coeff n ((PowerSeries.mk b).subst
        (X * Ring.inverse (PowerSeries.mk b) ^ (2 * n - 1))) = 0) : b = A395833 := by
  have ccB : constantCoeff (PowerSeries.mk b) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, h0]
  funext N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.lt_or_ge N 2 with hN | hN
    · interval_cases N
      · rw [h0, a0]
      · rw [h1, a1]
    have hd : (X : PowerSeries ℤ) ^ N ∣ PowerSeries.mk b - gf := by
      rw [X_pow_dvd_iff]
      intro j hj
      rw [map_sub, gf, coeff_mk, coeff_mk, ih j hj, sub_self]
    have hI := inv_congr ccB cc_gf hd
    have eb := hb N hN
    have ea := exist N hN
    rw [coeff_subst_formula _ ccB _ _ (by omega)] at eb
    rw [coeff_subst_formula _ cc_gf _ _ (by omega)] at ea
    have hs : ∑ d ∈ Finset.Ico 1 N, coeff d (PowerSeries.mk b) *
          coeff (N - d) (Ring.inverse (PowerSeries.mk b) ^ ((2 * N - 1) * d)) =
        ∑ d ∈ Finset.Ico 1 N, coeff d gf * coeff (N - d) (Ring.inverse gf ^ ((2 * N - 1) * d)) := by
      apply Finset.sum_congr rfl
      intro d hd'
      rw [Finset.mem_Ico] at hd'
      rw [coeff_congr (pow_congr hI _) (show N - d < N by omega), gf, coeff_mk, coeff_mk, ih d hd'.2]
    rw [hs] at eb
    rw [coeff_mk] at eb
    rw [show coeff N gf = A395833 N by rw [gf, coeff_mk]] at ea
    linarith

end A395833c2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a395833_c2.main :=
  ⟨A395833c2Proof.parent_main, A395833c2Proof.exist, A395833c2Proof.uniq⟩
