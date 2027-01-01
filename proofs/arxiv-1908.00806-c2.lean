import OMAStatements.S_arxiv_1908_00806_c2
import Mathlib

namespace CRankOne
open OMA.S_arxiv_1908_00806_c2 Polynomial

/-- three-term recurrence of the rank one functions -/
noncomputable def W (q : ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | 1 => X
  | (n + 2) => X * W q (n + 1) - C (1 - q⁻¹ ^ (2 * (n + 1))) * W q n

lemma W_monic (q : ℂ) : ∀ n, (W q n).Monic ∧ (W q n).natDegree = n
  | 0 => by simp [W]
  | 1 => by simp [W, monic_X]
  | (n + 2) => by
    obtain ⟨m1, d1⟩ := W_monic q (n + 1)
    obtain ⟨m0, d0⟩ := W_monic q n
    have hm : (X * W q (n + 1)).Monic := monic_X.mul m1
    have hd : (X * W q (n + 1)).natDegree = n + 2 := by
      rw [monic_X.natDegree_mul m1, d1, natDegree_X]; ring
    have hlt : (C (1 - q⁻¹ ^ (2 * (n + 1))) * W q n).degree < (X * W q (n + 1)).degree := by
      rw [← smul_eq_C_mul]
      refine (degree_smul_le _ _).trans_lt ?_
      rw [degree_eq_natDegree m0.ne_zero, degree_eq_natDegree hm.ne_zero, hd, d0]
      exact_mod_cast (by omega : n < n + 2)
    refine ⟨hm.sub_of_left hlt, ?_⟩
    change (X * W q (n + 1) - C (1 - q⁻¹ ^ (2 * (n + 1))) * W q n).natDegree = n + 2
    rw [natDegree_sub_eq_left_of_natDegree_lt (natDegree_lt_natDegree_of_degree_lt' hlt), hd]
where
  natDegree_lt_natDegree_of_degree_lt' {a b : ℂ[X]} (h : a.degree < b.degree) (hb : b.natDegree ≠ 0 := by omega) :
      a.natDegree < b.natDegree := by
    by_cases ha : a = 0
    · subst ha; simpa using Nat.pos_of_ne_zero hb
    · exact natDegree_lt_natDegree ha h

lemma sym_rec (q : ℂ) (n : ℕ) (x : ℂ) :
    sym (W q (n + 2)) x = (x + x⁻¹) * sym (W q (n + 1)) x - (1 - q⁻¹ ^ (2 * (n + 1))) * sym (W q n) x := by
  simp [sym, W]

lemma shift_up (q : ℂ) (hq : q ≠ 0) (x : ℂ) (hx : x ≠ 0) : ∀ n,
    sym (W q n) (q * x) = q ^ n * x⁻¹ * (sym (W q (n + 1)) x - x⁻¹ * sym (W q n) x)
  | 0 => by simp [sym, W]; field_simp
  | 1 => by
    rw [sym_rec]
    simp [sym, W]; field_simp; ring
  | (n + 2) => by
    have h1 := shift_up q hq x hx (n + 1)
    have h0 := shift_up q hq x hx n
    rw [sym_rec q n (q * x), h1, h0, sym_rec q (n + 1) x, sym_rec q n x]
    have e1 : q⁻¹ ^ (2 * (n + 1 + 1)) = (q ^ n)⁻¹ ^ 2 * q⁻¹ ^ 4 := by
      rw [inv_pow, inv_pow, inv_pow, ← pow_mul, ← mul_inv, ← pow_add]; congr 2; ring
    have e2 : q⁻¹ ^ (2 * (n + 1)) = (q ^ n)⁻¹ ^ 2 * q⁻¹ ^ 2 := by
      rw [inv_pow, inv_pow, inv_pow, ← pow_mul, ← mul_inv, ← pow_add]; congr 2; ring
    have e3 : q ^ (n + 1) = q ^ n * q := pow_succ _ _
    have e4 : q ^ (n + 2) = q ^ n * q ^ 2 := pow_add _ _ _
    rw [e1, e2, e3, e4]
    have hQ : q ^ n ≠ 0 := pow_ne_zero _ hq
    generalize q ^ n = Q at *
    generalize sym (W q (n + 1)) x = u
    generalize sym (W q n) x = v
    field_simp
    ring

lemma sym_inv (P : ℂ[X]) (x : ℂ) : sym P x⁻¹ = sym P x := by
  simp [sym, add_comm]

lemma shift_down (q : ℂ) (hq : q ≠ 0) (x : ℂ) (hx : x ≠ 0) (n : ℕ) :
    sym (W q n) (q⁻¹ * x) = q ^ n * x * (sym (W q (n + 1)) x - x * sym (W q n) x) := by
  have h := shift_up q hq x⁻¹ (inv_ne_zero hx) n
  rw [sym_inv, sym_inv, inv_inv] at h
  rw [← h, ← sym_inv]; congr 1; field_simp

lemma coef (x : ℂ) (hx : x ≠ 0) (h1 : x ^ 2 ≠ 1) :
    x⁻¹ ^ 2 / (x⁻¹ ^ 2 - 1) = - (1 / (x ^ 2 - 1)) := by
  have h2 : x ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h1
  have h3 : 1 - x ^ 2 ≠ 0 := fun h => h2 (by linear_combination -h)
  have : x⁻¹ ^ 2 - 1 = (1 - x ^ 2) / x ^ 2 := by field_simp
  rw [this]
  field_simp
  ring

lemma M_eq (q : ℂ) (k : ℤ) (f : ℂ → ℂ) (x : ℂ) (hx : x ≠ 0) (h1 : x ^ 2 ≠ 1) :
    M q k f x = (x ^ 2 * x ^ k * f (q * x) - (x ^ k)⁻¹ * f (q⁻¹ * x)) / (x ^ 2 - 1) := by
  rw [M, coef x hx h1, inv_zpow]; ring

lemma eig (q : ℂ) (hq : q ≠ 0) (n : ℕ) (x : ℂ) (hx : x ≠ 0) (h1 : x ^ 2 ≠ 1) :
    M q 0 (sym (W q n)) x = q ^ n * sym (W q n) x := by
  have h2 : x ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h1
  rw [M_eq q _ _ x hx h1, shift_up q hq x hx, shift_down q hq x hx, zpow_zero]
  field_simp
  ring

lemma raise (q : ℂ) (hq : q ≠ 0) (n : ℕ) (x : ℂ) (hx : x ≠ 0) (h1 : x ^ 2 ≠ 1) :
    M q 1 (sym (W q n)) x = q ^ n * sym (W q (n + 1)) x := by
  have h2 : x ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h1
  rw [M_eq q _ _ x hx h1, shift_up q hq x hx, shift_down q hq x hx, zpow_one]
  field_simp
  ring

lemma lower (q : ℂ) (hq : q ≠ 0) (n : ℕ) (x : ℂ) (hx : x ≠ 0) (h1 : x ^ 2 ≠ 1) :
    M q (-1) (sym (W q (n + 1))) x = q ^ (n + 1) * (1 - q⁻¹ ^ (2 * (n + 1))) * sym (W q n) x := by
  have h2 : x ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h1
  rw [M_eq q _ _ x hx h1, shift_up q hq x hx, shift_down q hq x hx, sym_rec, zpow_neg_one]
  generalize q⁻¹ ^ (2 * (n + 1)) = r
  field_simp
  ring

lemma lower0 (q : ℂ) (x : ℂ) (hx : x ≠ 0) (h1 : x ^ 2 ≠ 1) :
    M q (-1) (sym (W q 0)) x = 0 := by
  rw [M_eq q _ _ x hx h1, zpow_neg_one]
  simp [sym, W]
  left
  field_simp
  ring

lemma poly_ext (P Q : ℂ[X]) (h : ∀ x : ℂ, x ≠ 0 → x ^ 2 ≠ 1 → sym P x = sym Q x) : P = Q := by
  have key : (X ^ 2 - 4) * P = (X ^ 2 - 4) * Q := by
    refine Polynomial.funext fun y => ?_
    by_cases hy : y ^ 2 - 4 = 0
    · simp [hy]
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (y ^ 2 - 4) (n := 2) (by norm_num)
    have hp : (y + s) / 2 * ((y - s) / 2) = 1 := by linear_combination -hs / 4
    have hx : (y + s) / 2 ≠ 0 := left_ne_zero_of_mul_eq_one hp
    have hi : ((y + s) / 2)⁻¹ = (y - s) / 2 := inv_eq_of_mul_eq_one_right hp
    have h2 : ((y + s) / 2) ^ 2 ≠ 1 := by
      intro h2
      have h3 : (y + s) / 2 = (y - s) / 2 := by
        linear_combination -((y + s) / 2) * hp + ((y - s) / 2) * h2
      have h4 : s = 0 := by linear_combination h3
      rw [h4] at hs
      exact hy (by rw [← hs]; norm_num)
    have := h _ hx h2
    simp only [sym, hi] at this
    have e : (y + s) / 2 + (y - s) / 2 = y := by ring
    rw [e] at this
    simp [this]
  refine mul_left_cancel₀ ?_ key
  intro h0
  have := congrArg (eval 0) h0
  norm_num at this

lemma M_lin (q a b : ℂ) (k : ℤ) (P Q : ℂ[X]) (x : ℂ) :
    M q k (sym (C a * P + C b * Q)) x = a * M q k (sym P) x + b * M q k (sym Q) x := by
  simp [M, sym]; ring

lemma triangular (q : ℂ) (hq : q ≠ 0) : ∀ (n : ℕ) (R : ℂ[X]), R.degree < (n : ℕ) →
    ∃ R' : ℂ[X], R'.degree < (n : ℕ) ∧ (∀ m, m + 1 = n → R'.coeff m = q ^ m * R.coeff m) ∧
      ∀ x : ℂ, x ≠ 0 → x ^ 2 ≠ 1 → M q 0 (sym R) x = sym R' x := by
  intro n
  induction n with
  | zero =>
    intro R hR
    have : R = 0 := by simpa using hR
    subst this
    exact ⟨0, by simp, by simp, by simp [M, sym]⟩
  | succ n ih =>
    intro R hR
    obtain ⟨hm, hd⟩ := W_monic q n
    have hWc : (W q n).coeff n = 1 := by have := hm.coeff_natDegree; rwa [hd] at this
    have hWd : (W q n).degree = n := by rw [degree_eq_natDegree hm.ne_zero, hd]
    have hS : (R - C (R.coeff n) * W q n).degree < (n : ℕ) := by
      rw [degree_lt_iff_coeff_zero]
      intro j hj
      rcases hj.eq_or_lt with rfl | hj
      · simp [hWc]
      · have h1 : R.coeff j = 0 := (degree_lt_iff_coeff_zero _ _).1 hR j (by omega)
        have h2 : (W q n).coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [h1, h2]
    obtain ⟨S, s1, _, s3⟩ := ih _ hS
    refine ⟨C (q ^ n * R.coeff n) * W q n + C 1 * S, ?_, ?_, ?_⟩
    · rw [degree_lt_iff_coeff_zero]
      intro j hj
      have h1 : S.coeff j = 0 := (degree_lt_iff_coeff_zero _ _).1 s1 j (by omega)
      have h2 : (W q n).coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [coeff_add, coeff_C_mul, coeff_C_mul, h1, h2]; simp
    · intro m hmn
      obtain rfl : m = n := by omega
      have h1 : S.coeff m = 0 := (degree_lt_iff_coeff_zero _ _).1 s1 m le_rfl
      rw [coeff_add, coeff_C_mul, coeff_C_mul, h1, hWc]; simp
    · intro x hx h1
      have hR' : R = C (R.coeff n) * W q n + C 1 * (R - C (R.coeff n) * W q n) := by simp
      conv_lhs => rw [hR']
      rw [M_lin, s3 x hx h1, eig q hq n x hx h1]
      simp [sym]; ring

lemma uniq (q : ℂ) (hq : q ≠ 0) (hr : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (n : ℕ) (P : ℂ[X])
    (h : IsWhittaker q n P) : P = W q n := by
  obtain ⟨pm, pd, pe⟩ := h
  obtain ⟨hm, hd⟩ := W_monic q n
  by_contra hne
  have h0 : P - W q n ≠ 0 := sub_ne_zero.2 hne
  have hdeg : (P - W q n).degree < (n : ℕ) := by
    have := degree_sub_lt_of_monic pm hm (pd.trans hd.symm)
    rwa [degree_eq_natDegree pm.ne_zero, pd] at this
  set R := P - W q n with hR
  have hmn : R.natDegree < n := (natDegree_lt_iff_degree_lt h0).2 hdeg
  obtain ⟨R', _, r2, r3⟩ := triangular q hq (R.natDegree + 1) R
    (by rw [degree_eq_natDegree h0]; exact_mod_cast Nat.lt_succ_self _)
  have hRR : R' = C (q ^ n) * R := by
    refine poly_ext _ _ fun x hx h1 => ?_
    rw [← r3 x hx h1]
    have : R = C 1 * P + C (-1) * W q n := by rw [hR]; simp; ring
    rw [this, M_lin, pe x hx h1, eig q hq n x hx h1]
    simp [sym]; ring
  have h2 := r2 R.natDegree rfl
  rw [hRR, coeff_C_mul] at h2
  have h3 : R.coeff R.natDegree ≠ 0 := by
    rw [coeff_natDegree]; exact leadingCoeff_ne_zero.2 h0
  have h4 := mul_right_cancel₀ h3 h2
  apply hr (n - R.natDegree) (by omega)
  have h5 : q ^ n = q ^ (n - R.natDegree) * q ^ R.natDegree := by rw [← pow_add]; congr 1; omega
  rw [h5] at h4
  exact mul_right_cancel₀ (pow_ne_zero R.natDegree hq) (by rw [h4, one_mul])
where
  degree_sub_lt_of_monic {A B : ℂ[X]} (hA : A.Monic) (hB : B.Monic) (h : A.natDegree = B.natDegree) :
      (A - B).degree < A.degree :=
    degree_sub_lt (by rw [degree_eq_natDegree hA.ne_zero, degree_eq_natDegree hB.ne_zero, h]) hA.ne_zero
      (by rw [hA.leadingCoeff, hB.leadingCoeff])

lemma whit (q : ℂ) (hq : q ≠ 0) (n : ℕ) : IsWhittaker q n (W q n) :=
  ⟨(W_monic q n).1, (W_monic q n).2, eig q hq n⟩

lemma qsys (q : ℂ) (hq : q ≠ 0) (k : ℤ) (f : ℂ → ℂ) (x : ℂ) (hx : x ≠ 0) (h1 : x ^ 2 ≠ 1)
    (h2 : (q * x) ^ 2 ≠ 1) (h3 : (q⁻¹ * x) ^ 2 ≠ 1) :
    M q k (M q (k + 1) f) x = q * M q (k + 1) (M q k f) x ∧
      q * M q (k + 1) (M q (k - 1) f) x = M q k (M q k f) x - q ^ (-k) * f x := by
  have hqx : q * x ≠ 0 := mul_ne_zero hq hx
  have hqx' : q⁻¹ * x ≠ 0 := mul_ne_zero (inv_ne_zero hq) hx
  have e1 : q * (q⁻¹ * x) = x := by field_simp
  have e2 : q⁻¹ * (q * x) = x := by field_simp
  simp only [M_eq q _ _ x hx h1, M_eq q _ _ _ hqx h2, M_eq q _ _ _ hqx' h3, e1, e2, mul_zpow,
    zpow_add₀ hx, zpow_add₀ hq, zpow_sub₀ hx, zpow_sub₀ hq, zpow_add₀ (inv_ne_zero hq),
    zpow_sub₀ (inv_ne_zero hq), zpow_one, inv_zpow, zpow_neg]
  have hX : x ^ k ≠ 0 := zpow_ne_zero _ hx
  have hQ : q ^ k ≠ 0 := zpow_ne_zero _ hq
  generalize x ^ k = Y at *
  generalize q ^ k = Q at *
  generalize f (q * (q * x)) = a
  generalize f (q⁻¹ * (q⁻¹ * x)) = b
  generalize f x = c
  have d1 : x ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h1
  have d2 : q ^ 2 * x ^ 2 - 1 ≠ 0 := by rw [← mul_pow]; exact sub_ne_zero.2 h2
  have d3 : x ^ 2 - q ^ 2 ≠ 0 := by
    intro h
    apply h3
    field_simp
    linear_combination h
  have r2 : (q * x) ^ 2 - 1 = q ^ 2 * x ^ 2 - 1 := by ring
  have r3 : (q⁻¹ * x) ^ 2 - 1 = (x ^ 2 - q ^ 2) / q ^ 2 := by field_simp
  rw [r2, r3]
  generalize hD : q ^ 2 * x ^ 2 - 1 = D at d2 ⊢
  constructor
  · field_simp
    subst hD
    ring
  · field_simp
    subst hD
    ring

end CRankOne

open CRankOne OMA.S_arxiv_1908_00806_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1908_00806_c2.main := by
  intro q hq hr
  refine ⟨fun n => ⟨W q n, whit q hq n, fun P hP => uniq q hq hr n P hP⟩, ?_, ?_, ?_⟩
  · intro n P P' hP hP' x hx h1
    rw [uniq q hq hr n P hP, uniq q hq hr (n + 1) P' hP']
    exact ⟨raise q hq n x hx h1, lower q hq n x hx h1⟩
  · intro P hP x hx h1
    rw [uniq q hq hr 0 P hP]
    exact lower0 q x hx h1
  · intro k f x hx h1 h2 h3
    exact qsys q hq k f x hx h1 h2 h3
