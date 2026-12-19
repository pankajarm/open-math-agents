import OMAStatements.S_mo_124802
import Mathlib
-- Credit: @pankajarm

namespace OMA.X124802
open Matrix

section
variable {n : Nat}

theorem real_nonneg (H : Matrix (Fin n) (Fin n) ℚ) (hpos : ∀ v : Fin n → ℚ, v ≠ 0 → 0 < v ⬝ᵥ H *ᵥ v)
    (a : Fin n → ℝ) : 0 ≤ a ⬝ᵥ (H.map (Rat.cast : ℚ → ℝ)) *ᵥ a := by
  have hd : DenseRange (fun q : Fin n → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  have hc : Continuous (fun a : Fin n → ℝ => a ⬝ᵥ (H.map (Rat.cast : ℚ → ℝ)) *ᵥ a) := by
    fun_prop
  refine hd.induction_on a (isClosed_le continuous_const hc) ?_
  intro q
  have : (fun i => (q i : ℝ)) ⬝ᵥ (H.map (Rat.cast : ℚ → ℝ)) *ᵥ (fun i => (q i : ℝ)) =
      ((q ⬝ᵥ H *ᵥ q : ℚ) : ℝ) := by
    simp [dotProduct, mulVec, Rat.cast_sum, Rat.cast_mul]
  rw [this]
  by_cases hq : q = 0
  · subst hq; simp
  · exact_mod_cast (hpos q hq).le

theorem real_pos (H : Matrix (Fin n) (Fin n) ℚ) (hsym : Hᵀ = H)
    (hpos : ∀ v : Fin n → ℚ, v ≠ 0 → 0 < v ⬝ᵥ H *ᵥ v)
    (a : Fin n → ℝ) (ha : a ≠ 0) : 0 < a ⬝ᵥ (H.map (Rat.cast : ℚ → ℝ)) *ᵥ a := by
  rcases (real_nonneg H hpos a).lt_or_eq with h | h
  · exact h
  exfalso
  have hpsd : (H.map (Rat.cast : ℚ → ℝ)).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => real_nonneg H hpos x⟩
    unfold IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial, ← transpose_map, hsym]
  have h0 : (H.map (Rat.cast : ℚ → ℝ)) *ᵥ a = 0 :=
    (hpsd.dotProduct_mulVec_zero_iff a).mp (by simpa using h.symm)
  have hdet : (H.map (Rat.cast : ℚ → ℝ)).det = 0 := exists_mulVec_eq_zero_iff.mp ⟨a, ha, h0⟩
  have hdet' : H.det = 0 := by
    have : ((H.det : ℚ) : ℝ) = 0 := by
      rw [← hdet, show H.map (Rat.cast : ℚ → ℝ) = (Rat.castHom ℝ).mapMatrix H from rfl,
        ← RingHom.map_det]; rfl
    exact_mod_cast this
  obtain ⟨w, hw, hw0⟩ := exists_mulVec_eq_zero_iff.mpr hdet'
  have := hpos w hw
  rw [hw0, dotProduct_zero] at this
  exact lt_irrefl _ this

theorem complex_re (H : Matrix (Fin n) (Fin n) ℚ) (hsym : Hᵀ = H) (v : Fin n → ℂ) :
    (star v ⬝ᵥ (H.map (Rat.cast : ℚ → ℂ)) *ᵥ v).re =
      (fun i => (v i).re) ⬝ᵥ (H.map (Rat.cast : ℚ → ℝ)) *ᵥ (fun i => (v i).re) +
      (fun i => (v i).im) ⬝ᵥ (H.map (Rat.cast : ℚ → ℝ)) *ᵥ (fun i => (v i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, map_apply, Pi.star_apply,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ratCast_re,
    Complex.ratCast_im, Complex.mul_im, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

theorem eig_real (H : Matrix (Fin n) (Fin n) ℚ) (hsym : Hᵀ = H)
    (hpos : ∀ v : Fin n → ℚ, v ≠ 0 → 0 < v ⬝ᵥ H *ᵥ v)
    (M : Matrix (Fin n) (Fin n) ℚ) (hM : H * M = Mᵀ * H) (z : ℂ)
    (hz : ((M.map (Rat.cast : ℚ → ℂ)).charpoly).eval z = 0) : z.im = 0 := by
  rw [eval_charpoly] at hz
  obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.mpr hz
  set Mc := M.map (Rat.cast : ℚ → ℂ)
  set Hc := H.map (Rat.cast : ℚ → ℂ)
  have hMv : Mc *ᵥ v = z • v := by
    rw [sub_mulVec, sub_eq_zero] at hv0
    rw [← hv0]; simp [scalar_apply, smul_eq_diagonal_mul]
  have hHc : Hc * Mc = Mcᵀ * Hc := by
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℚ => (Rat.castHom ℂ).mapMatrix A) hM
    simp only [map_mul, RingHom.mapMatrix_apply] at h
    rw [transpose_map] at h
    exact h
  have hstar : Mcᴴ = Mcᵀ := by
    ext a b; simp [Mc, conjTranspose_apply]
  set q := star v ⬝ᵥ Hc *ᵥ v
  have e1 : star v ⬝ᵥ (Hc * Mc) *ᵥ v = z * q := by
    rw [← mulVec_mulVec, hMv, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have e2 : star v ⬝ᵥ (Mcᵀ * Hc) *ᵥ v = star z * q := by
    rw [← mulVec_mulVec, ← hstar, dotProduct_mulVec, ← star_mulVec, hMv, star_smul,
      smul_dotProduct, smul_eq_mul]
  rw [hHc, e2] at e1
  have hq : q ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    rw [complex_re H hsym v, Complex.zero_re] at hre
    have hv' : (fun i => (v i).re) ≠ 0 ∨ (fun i => (v i).im) ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hv; funext i
      apply Complex.ext
      · exact congrFun hc.1 i
      · exact congrFun hc.2 i
    have n1 := real_nonneg H hpos (fun i => (v i).re)
    have n2 := real_nonneg H hpos (fun i => (v i).im)
    rcases hv' with h | h
    · have := real_pos H hsym hpos _ h; linarith
    · have := real_pos H hsym hpos _ h; linarith
  have : star z = z := mul_right_cancel₀ hq e1
  exact Complex.conj_eq_iff_im.mp this

end
open Polynomial
open Polynomial

section
variable {ι : Type} [Fintype ι]

theorem mv_pos (P : MvPolynomial ι ℚ) (hnn : ∀ d, 0 ≤ P.coeff d) (hP : P ≠ 0)
    (z : ι → ℝ) (hz : ∀ j, 0 < z j) : 0 < MvPolynomial.eval₂ (algebraMap ℚ ℝ) z P := by
  rw [MvPolynomial.eval₂_eq']
  apply Finset.sum_pos
  · intro d hd
    apply mul_pos
    · have h1 := hnn d
      have h2 : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have : 0 < P.coeff d := lt_of_le_of_ne h1 (Ne.symm h2)
      simpa using this
    · exact Finset.prod_pos (fun j _ => pow_pos (hz j) _)
  · exact Finset.nonempty_of_ne_empty (by
      intro h; apply hP; rw [← MvPolynomial.support_eq_empty]; exact h)

theorem mv_neg (P : MvPolynomial ι ℚ) (g : ℕ) (hhom : ∀ d ∈ P.support, ∑ i, d i = g)
    (z : ι → ℝ) : MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun j => -z j) P =
      (-1) ^ g * MvPolynomial.eval₂ (algebraMap ℚ ℝ) z P := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have : ∏ i, (-z i) ^ d i = (-1) ^ g * ∏ i, z i ^ d i := by
    rw [Finset.prod_congr rfl (fun i _ => neg_pow (z i) (d i)), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hhom d hd]
  rw [this]; ring

theorem root_loc [DecidableEq ι] (P : MvPolynomial ι ℚ) (g : ℕ) (hhom : ∀ d ∈ P.support, ∑ i, d i = g)
    (hnn : ∀ d, 0 ≤ P.coeff d) (hP : P ≠ 0) (i : ι) (x : ℝ)
    (hx : MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun j => if j = i then x - 1 else x) P = 0) :
    0 ≤ x ∧ x ≤ 1 := by
  by_contra hc
  rcases not_and_or.mp hc with h | h
  · push Not at h
    have hpos := mv_pos P hnn hP (fun j => -(if j = i then x - 1 else x))
      (fun j => by split_ifs <;> linarith)
    have e := mv_neg P g hhom (fun j => -(if j = i then x - 1 else x))
    simp only [neg_neg] at e
    rw [hx] at e
    have h2 : ((-1 : ℝ) ^ g) ≠ 0 := pow_ne_zero _ (by norm_num)
    rcases mul_eq_zero.mp e.symm with h3 | h3
    · exact h2 h3
    · linarith
  · push Not at h
    have hpos := mv_pos P hnn hP (fun j => if j = i then x - 1 else x)
      (fun j => by split_ifs <;> linarith)
    linarith

theorem prod_roots_aux (s : Multiset ℂ) (hs : ∀ z ∈ s, z.im = 0 ∧ 0 < z.re ∧ z.re ≤ 1) :
    ‖s.prod‖ ≤ 1 ∧ (‖s.prod‖ = 1 → ∀ z ∈ s, z = 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    obtain ⟨ih1, ih2⟩ := ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
    have hna : ‖a‖ = a.re := by
      have : a = (a.re : ℂ) := Complex.ext (by simp) (by simp [ha.1])
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by simpa using ha.2.1)]
      simp
    rw [Multiset.prod_cons, norm_mul, hna]
    have hn0 := norm_nonneg s.prod
    refine ⟨by nlinarith [ha.2.1, ha.2.2], fun h1 z hz => ?_⟩
    have hre : a.re = 1 := by nlinarith [ha.2.1, ha.2.2]
    have hs1 : ‖s.prod‖ = 1 := by rw [hre, one_mul] at h1; exact h1
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact Complex.ext (by simpa using hre) (by simpa using ha.1)
    · exact ih2 hs1 z hz

theorem int_charpoly (p : ℤ[X]) (hm : p.Monic)
    (hr : ∀ z : ℂ, (p.map (Int.castRingHom ℂ)).eval z = 0 → z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1) :
    ∃ m k : ℕ, p = X ^ m * (X - 1) ^ k := by
  obtain ⟨q, hpq, hndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hm.ne_zero 0
  simp only [map_zero, sub_zero] at hpq hndvd
  set m := p.rootMultiplicity 0
  have hqm : q.Monic := (monic_X_pow m).of_mul_monic_left (hpq ▸ hm)
  have hq0 : q.coeff 0 ≠ 0 := by
    intro h; apply hndvd
    have : X - C (0 : ℤ) ∣ q := by
      rw [dvd_iff_isRoot, IsRoot, ← coeff_zero_eq_eval_zero]; exact h
    simpa using this
  set qC := q.map (Int.castRingHom ℂ)
  have hqCm : qC.Monic := hqm.map _
  have hspl : Splits qC := IsAlgClosed.splits qC
  have hroots : ∀ z ∈ qC.roots, z.im = 0 ∧ 0 < z.re ∧ z.re ≤ 1 := by
    intro z hz
    have hz0 : qC.eval z = 0 := (mem_roots hqCm.ne_zero).mp hz
    have hpz : (p.map (Int.castRingHom ℂ)).eval z = 0 := by
      rw [hpq, Polynomial.map_mul, eval_mul, hz0, mul_zero]
    obtain ⟨h1, h2, h3⟩ := hr z hpz
    refine ⟨h1, lt_of_le_of_ne h2 ?_, h3⟩
    intro h4
    have : z = 0 := Complex.ext h4.symm h1
    subst this
    apply hq0
    have : (q.coeff 0 : ℂ) = 0 := by
      rw [← hz0, coeff_zero_eq_eval_zero, eval_map]
      simp [eval₂_at_zero, coeff_zero_eq_eval_zero]
    exact_mod_cast this
  obtain ⟨hle, heq⟩ := prod_roots_aux _ hroots
  have hc := hspl.coeff_zero_eq_prod_roots_of_monic hqCm
  have hnorm : ‖qC.coeff 0‖ = ‖qC.roots.prod‖ := by
    rw [hc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hge : 1 ≤ ‖qC.coeff 0‖ := by
    rw [coeff_map]
    simp only [eq_intCast]
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hq0
  have hall := heq (le_antisymm hle (by rw [← hnorm]; exact hge))
  have hrep : qC.roots = Multiset.replicate (Multiset.card qC.roots) 1 :=
    Multiset.eq_replicate_of_mem hall
  have hqC : qC = (X - 1) ^ (Multiset.card qC.roots) := by
    conv_lhs => rw [hspl.eq_prod_roots_of_monic hqCm, hrep]
    simp
  obtain ⟨k, hqC'⟩ : ∃ k, qC = (X - 1) ^ k := ⟨_, hqC⟩
  refine ⟨m, k, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [hpq, Polynomial.map_mul, Polynomial.map_mul]
  change _ * qC = _
  rw [hqC', Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_one]

end
open Matrix
open Matrix

section
variable {n : Nat} (H : Matrix (Fin n) (Fin n) ℚ)
  (hpos : ∀ v : Fin n → ℚ, v ≠ 0 → 0 < v ⬝ᵥ H *ᵥ v)

include hpos in
theorem quad_nonneg (v : Fin n → ℚ) : 0 ≤ v ⬝ᵥ H *ᵥ v := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact (hpos v hv).le

include hpos in
theorem quad_zero (v : Fin n → ℚ) (h : v ⬝ᵥ H *ᵥ v = 0) : v = 0 := by
  by_contra hv; have := hpos v hv; linarith

theorem quad_sa (A : Matrix (Fin n) (Fin n) ℚ) (hA : H * A = Aᵀ * H) (v : Fin n → ℚ) :
    (A *ᵥ v) ⬝ᵥ H *ᵥ (A *ᵥ v) = v ⬝ᵥ (H * (A * A)) *ᵥ v := by
  have e1 : (A *ᵥ v) ⬝ᵥ H *ᵥ (A *ᵥ v) = v ⬝ᵥ Aᵀ *ᵥ (H *ᵥ (A *ᵥ v)) := by
    rw [dotProduct_mulVec v Aᵀ, vecMul_transpose]
  rw [e1, mulVec_mulVec, mulVec_mulVec, ← hA, mul_assoc]

theorem mat_eq_zero_of_mulVec (A : Matrix (Fin n) (Fin n) ℚ) (h : ∀ v, A *ᵥ v = 0) : A = 0 := by
  ext a b
  have := congrFun (h (Pi.single b 1)) a
  simpa [mulVec_single] using this

include hpos in
theorem sa_sq_zero (A : Matrix (Fin n) (Fin n) ℚ) (hA : H * A = Aᵀ * H) (h2 : A * A = 0) :
    A = 0 := by
  apply mat_eq_zero_of_mulVec
  intro v
  apply quad_zero H hpos
  rw [quad_sa H A hA, h2, mul_zero, zero_mulVec, dotProduct_zero]

theorem sa_pow (N : Matrix (Fin n) (Fin n) ℚ) (hN : H * N = Nᵀ * H) (m : ℕ) :
    H * N ^ m = (N ^ m)ᵀ * H := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, hN, ← mul_assoc, ← transpose_mul, ← pow_succ', ← pow_succ]

include hpos in
theorem sa_nil (N : Matrix (Fin n) (Fin n) ℚ) (hN : H * N = Nᵀ * H) (K : ℕ) (hK : N ^ K = 0) :
    N = 0 := by
  have key : ∀ j, N ^ (2 ^ j) = 0 → N = 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro h
      apply ih
      apply sa_sq_zero H hpos _ (sa_pow H N hN _)
      rw [← pow_add, ← two_mul, ← pow_succ']
      exact h
  exact key K (pow_eq_zero_of_le (Nat.lt_two_pow_self).le hK)

include hpos in
theorem idem_of (M : Matrix (Fin n) (Fin n) ℚ) (hM : H * M = Mᵀ * H) (m k : ℕ)
    (hz : M ^ m * (M - 1) ^ k = 0) : M * M = M := by
  have hc : Commute M (M - 1) := (Commute.refl M).sub_right (Commute.one_right M)
  have hN : H * (M * M - M) = (M * M - M)ᵀ * H := by
    have e : H * M * M = Mᵀ * Mᵀ * H := by rw [hM, mul_assoc, hM, ← mul_assoc]
    rw [transpose_sub, transpose_mul, mul_sub, sub_mul, ← mul_assoc, e, hM]
  have hK : (M * M - M) ^ (m + k) = 0 := by
    have : M * M - M = M * (M - 1) := by rw [mul_sub, mul_one]
    rw [this, hc.mul_pow, add_comm m k, pow_add, pow_add,
      show M ^ k * M ^ m * ((M - 1) ^ k * (M - 1) ^ m) =
        M ^ k * (M ^ m * (M - 1) ^ k) * (M - 1) ^ m by simp only [mul_assoc], hz,
      mul_zero, zero_mul]
  have := sa_nil H hpos _ hN _ hK
  exact sub_eq_zero.mp this

include hpos in
theorem orth_of {ι : Type} [Fintype ι] [DecidableEq ι] (Ms : ι → Matrix (Fin n) (Fin n) ℚ)
    (hsum : ∑ j, Ms j = 1) (hsa : ∀ j, H * Ms j = (Ms j)ᵀ * H)
    (hid : ∀ j, Ms j * Ms j = Ms j) (i j : ι) (hij : i ≠ j) : Ms j * Ms i = 0 := by
  apply mat_eq_zero_of_mulVec
  intro v
  set w := Ms i *ᵥ v
  have hw : Ms i *ᵥ w = w := by simp only [w, mulVec_mulVec, hid]
  have hterm : ∀ l, w ⬝ᵥ H *ᵥ (Ms l *ᵥ w) = (Ms l *ᵥ w) ⬝ᵥ H *ᵥ (Ms l *ᵥ w) := by
    intro l
    rw [quad_sa H _ (hsa l), hid, mulVec_mulVec]
  have hs : ∑ l, (Ms l *ᵥ w) ⬝ᵥ H *ᵥ (Ms l *ᵥ w) = w ⬝ᵥ H *ᵥ w := by
    simp_rw [← hterm, ← dotProduct_sum, ← mulVec_sum, ← sum_mulVec, hsum, one_mulVec]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hw] at hs
  have hrest : ∑ l ∈ Finset.univ.erase i, (Ms l *ᵥ w) ⬝ᵥ H *ᵥ (Ms l *ᵥ w) = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun l _ => quad_nonneg H hpos _)] at hrest
  have := quad_zero H hpos _ (hrest j (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩))
  rw [← mulVec_mulVec]
  exact this

end

section
open Polynomial

theorem spec_charpoly {r N : ℕ} (Ez : Fin (r + 1) → Matrix (Fin N) (Fin N) ℤ) (hsum : ∑ j, Ez j = 1)
    (P : MvPolynomial (Fin (r + 1)) ℚ)
    (hrr : P ^ 2 = (∑ j : Fin (r + 1), (MvPolynomial.X j : MvPolynomial (Fin (r + 1)) ℚ) •
        (Ez j).map (Int.cast : ℤ → MvPolynomial (Fin (r + 1)) ℚ)).det) (i : Fin (r + 1)) :
    ((Ez i).map (Int.cast : ℤ → ℚ)).charpoly =
      (MvPolynomial.eval₂Hom (Polynomial.C : ℚ →+* ℚ[X])
        (fun j => if j = i then (X - 1 : ℚ[X]) else X) P) ^ 2 := by
  set φ := MvPolynomial.eval₂Hom (Polynomial.C : ℚ →+* ℚ[X])
    (fun j => if j = i then (X - 1 : ℚ[X]) else X)
  rw [← map_pow, hrr, RingHom.map_det, Matrix.charpoly]
  congr 1
  ext a b
  have hab : ∑ j, Ez j a b = (1 : Matrix (Fin N) (Fin N) ℤ) a b := by
    rw [← hsum, Matrix.sum_apply]
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, map_sum, Matrix.charmatrix_apply]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_intCast]
  have e1 : ∀ j, φ (MvPolynomial.X j) = X - (if j = i then 1 else 0) := by
    intro j; simp only [φ, MvPolynomial.eval₂Hom_X']; split_ifs <;> simp
  simp only [e1, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Int.cast_sum, hab, Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem eval_spec {r : ℕ} (P : MvPolynomial (Fin (r + 1)) ℚ) (i : Fin (r + 1)) (x : ℝ) :
    ((MvPolynomial.eval₂Hom (Polynomial.C : ℚ →+* ℚ[X])
        (fun j => if j = i then (X - 1 : ℚ[X]) else X) P).map (algebraMap ℚ ℝ)).eval x =
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun j => if j = i then x - 1 else x) P := by
  rw [eval_map, MvPolynomial.coe_eval₂Hom]
  have := MvPolynomial.eval₂_comp_left (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) x)
    (Polynomial.C : ℚ →+* ℚ[X]) (fun j => if j = i then (X - 1 : ℚ[X]) else X) P
  rw [Polynomial.coe_eval₂RingHom] at this
  rw [this]
  congr 1
  · ext q; simp
  · funext j; simp only [Function.comp_apply, Polynomial.coe_eval₂RingHom]
    split_ifs <;> simp

end


section
open Polynomial

theorem charpoly_shape {N : ℕ} (Ez : Matrix (Fin N) (Fin N) ℤ) (Hs : Matrix (Fin N) (Fin N) ℚ)
    (hsym : Hsᵀ = Hs) (hpos : ∀ v : Fin N → ℚ, v ≠ 0 → 0 < v ⬝ᵥ Hs *ᵥ v)
    (hsa : Hs * Ez.map (Int.cast : ℤ → ℚ) = (Ez.map (Int.cast : ℤ → ℚ))ᵀ * Hs)
    {r : ℕ} (g : ℕ) (P : MvPolynomial (Fin (r + 1)) ℚ) (hhom : ∀ d ∈ P.support, ∑ i, d i = g)
    (hnn : ∀ d, 0 ≤ P.coeff d) (hP : P ≠ 0) (i : Fin (r + 1))
    (hspec : (Ez.map (Int.cast : ℤ → ℚ)).charpoly =
      (MvPolynomial.eval₂Hom (Polynomial.C : ℚ →+* ℚ[X])
        (fun j => if j = i then (X - 1 : ℚ[X]) else X) P) ^ 2) :
    ∃ m k : ℕ, (Ez.map (Int.cast : ℤ → ℚ)).charpoly = X ^ m * (X - 1) ^ k := by
  set R := MvPolynomial.eval₂Hom (Polynomial.C : ℚ →+* ℚ[X])
    (fun j => if j = i then (X - 1 : ℚ[X]) else X) P
  have hroots : ∀ z : ℂ, (Ez.charpoly.map (Int.castRingHom ℂ)).eval z = 0 →
      z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1 := by
    intro z hz
    have hmap : (Ez.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℂ) = Ez.map (Int.castRingHom ℂ) := by
      ext a b; simp
    have hcz : Ez.charpoly.map (Int.castRingHom ℂ) =
        ((Ez.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℂ)).charpoly := by
      rw [hmap, charpoly_map]
    have him : z.im = 0 := eig_real Hs hsym hpos _ hsa z (by rw [← hcz]; exact hz)
    have hzx : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hrz : Ez.charpoly.map (Int.castRingHom ℝ) = (R.map (algebraMap ℚ ℝ)) ^ 2 := by
      have : Ez.map (Int.cast : ℤ → ℚ) = Ez.map (Int.castRingHom ℚ) := rfl
      rw [← Polynomial.map_pow, ← hspec, this, charpoly_map, Polynomial.map_map,
        RingHom.ext_int ((algebraMap ℚ ℝ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ)]
    have hcr : (Ez.charpoly.map (Int.castRingHom ℂ)).eval (z.re : ℂ) =
        (((Ez.charpoly.map (Int.castRingHom ℝ)).eval z.re : ℝ) : ℂ) := by
      have := Polynomial.hom_eval₂ Ez.charpoly (Int.castRingHom ℝ) Complex.ofRealHom z.re
      rw [RingHom.ext_int (Complex.ofRealHom.comp (Int.castRingHom ℝ)) (Int.castRingHom ℂ)] at this
      rw [eval_map, eval_map]
      exact this.symm
    rw [hzx, hcr, hrz, eval_pow] at hz
    have h0 : (R.map (algebraMap ℚ ℝ)).eval z.re = 0 := by
      have : ((R.map (algebraMap ℚ ℝ)).eval z.re) ^ 2 = 0 := by exact_mod_cast hz
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    rw [eval_spec] at h0
    exact ⟨him, root_loc P g hhom hnn hP i z.re h0⟩
  obtain ⟨m, k, hmk⟩ := int_charpoly Ez.charpoly (charpoly_monic Ez) hroots
  refine ⟨m, k, ?_⟩
  have : Ez.map (Int.cast : ℤ → ℚ) = Ez.map (Int.castRingHom ℚ) := rfl
  rw [this, charpoly_map, hmk]
  simp

end


section
open Polynomial

theorem core {r g : ℕ} (Ez : Fin (r + 1) → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ)
    (hsum : ∑ j, Ez j = 1) (G : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ)
    (hG : ∀ v : Fin (2 * g) → ℚ, v ≠ 0 → 0 < ∑ a : Fin (2 * g), ∑ b : Fin (2 * g), v a * G a b * v b)
    (hros : ∀ i, G * (Ez i).map (Int.cast : ℤ → ℚ) = ((Ez i).map (Int.cast : ℤ → ℚ))ᵀ * G)
    (P : MvPolynomial (Fin (r + 1)) ℚ) (hhom : ∀ d ∈ P.support, ∑ i, d i = g)
    (hnn : ∀ d, 0 ≤ P.coeff d) (h1 : MvPolynomial.eval (fun _ => (1 : ℚ)) P = 1)
    (hrr : P ^ 2 = (∑ j : Fin (r + 1), (MvPolynomial.X j : MvPolynomial (Fin (r + 1)) ℚ) •
        (Ez j).map (Int.cast : ℤ → MvPolynomial (Fin (r + 1)) ℚ)).det) :
    (∀ i, Ez i * Ez i = Ez i) ∧ (∀ i j, i ≠ j → Ez j * Ez i = 0) ∧
    ∃ d : Fin (r + 1) → ℕ, (∑ i, d i = g) ∧ ∀ i,
      ((Ez i).map (Int.cast : ℤ → ℚ)).charpoly = X ^ (2 * g - 2 * d i) * (X - 1) ^ (2 * d i) := by
  set Hs := G + Gᵀ with hHs
  have hsym : Hsᵀ = Hs := by rw [hHs, transpose_add, transpose_transpose, add_comm]
  have hpos : ∀ v : Fin (2 * g) → ℚ, v ≠ 0 → 0 < v ⬝ᵥ Hs *ᵥ v := by
    intro v hv
    have e1 : v ⬝ᵥ G *ᵥ v = ∑ a, ∑ b, v a * G a b * v b := by
      simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    have e2 : v ⬝ᵥ Gᵀ *ᵥ v = v ⬝ᵥ G *ᵥ v := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [hHs, add_mulVec, dotProduct_add, e2, e1]
    have := hG v hv; linarith
  set Mq := fun i => (Ez i).map (Int.cast : ℤ → ℚ) with hMq
  have hsa : ∀ i, Hs * Mq i = (Mq i)ᵀ * Hs := by
    intro i
    have h := hros i
    have ht := congrArg transpose h
    rw [transpose_mul, transpose_mul, transpose_transpose] at ht
    simp only [hHs, Mq, add_mul, mul_add, transpose_add, h]
    rw [ht]
  have hP : P ≠ 0 := by
    intro h; rw [h] at h1; simp at h1
  have hshape : ∀ i, ∃ m k : ℕ, (Mq i).charpoly = X ^ m * (X - 1) ^ k := fun i =>
    charpoly_shape (Ez i) Hs hsym hpos (hsa i) g P hhom hnn hP i (spec_charpoly Ez hsum P hrr i)
  choose m k hmk using hshape
  have hidq : ∀ i, Mq i * Mq i = Mq i := by
    intro i
    have hz := aeval_self_charpoly (Mq i)
    rw [hmk i] at hz
    simp only [map_mul, map_pow, aeval_X, map_sub, map_one] at hz
    exact idem_of Hs hpos (Mq i) (hsa i) (m i) (k i) hz
  have hsumq : ∑ j, Mq j = 1 := by
    ext a b
    rw [Matrix.sum_apply]
    simp only [Mq, Matrix.map_apply]
    rw [← Int.cast_sum, ← Matrix.sum_apply, hsum, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hinj : ∀ A B : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ,
      A.map (Int.cast : ℤ → ℚ) = B.map (Int.cast : ℤ → ℚ) → A = B := by
    intro A B h
    ext a b
    have := congrFun (congrFun h a) b
    simpa using this
  have hmapmul : ∀ A B : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ,
      (A * B).map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B.map (Int.cast : ℤ → ℚ) :=
    fun A B => Matrix.map_mul (f := Int.castRingHom ℚ)
  refine ⟨fun i => hinj _ _ (by rw [hmapmul]; exact hidq i), fun i j hij => hinj _ _ (by
    rw [hmapmul, Matrix.map_zero _ (by simp)]
    exact orth_of Hs hpos Mq hsumq hsa hidq i j hij), ?_⟩
  -- dimensions
  set R := fun i => MvPolynomial.eval₂Hom (Polynomial.C : ℚ →+* ℚ[X])
    (fun j => if j = i then (X - 1 : ℚ[X]) else X) P
  have hm1 : (X - 1 : ℚ[X]).Monic := by simpa using monic_X_sub_C (1 : ℚ)
  have hnc : (X - 1 : ℚ[X]).nextCoeff = -1 := by simpa using nextCoeff_X_sub_C (1 : ℚ)
  have hnd : (X - 1 : ℚ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℚ)
  have hrp : ∀ b, rootMultiplicity 1 ((X - 1 : ℚ[X]) ^ b) = b := fun b => by
    simpa using rootMultiplicity_X_sub_C_pow (1 : ℚ) b
  have hne : ∀ a b : ℕ, (X ^ a * (X - 1) ^ b : ℚ[X]) ≠ 0 := fun a b =>
    ((monic_X_pow a).mul (hm1.pow b)).ne_zero
  have hrm : ∀ i, k i = 2 * rootMultiplicity 1 (R i) := by
    intro i
    have hsp := spec_charpoly Ez hsum P hrr i
    have hRne : R i * R i ≠ 0 := by
      intro h0; apply hne (m i) (k i); rw [← hmk i]; show (Mq i).charpoly = 0
      rw [hsp, sq]; exact h0
    have e1 : rootMultiplicity 1 (Mq i).charpoly = k i := by
      rw [hmk i, rootMultiplicity_mul (hne _ _), hrp, rootMultiplicity_eq_zero (by simp)]
      simp
    have e2 : rootMultiplicity 1 (Mq i).charpoly = 2 * rootMultiplicity 1 (R i) := by
      show rootMultiplicity 1 ((Ez i).map (Int.cast : ℤ → ℚ)).charpoly = _
      rw [hsp, sq, rootMultiplicity_mul hRne, two_mul]
    omega
  have hdeg : ∀ i, m i + k i = 2 * g := by
    intro i
    have := charpoly_natDegree_eq_dim (Mq i)
    rw [hmk i, natDegree_mul (pow_ne_zero _ X_ne_zero)
      (pow_ne_zero _ hm1.ne_zero), natDegree_X_pow,
      natDegree_pow, hnd, Fintype.card_fin] at this
    omega
  have htr : ∀ i, (Mq i).trace = (k i : ℚ) := by
    intro i
    rw [trace_eq_neg_charpoly_nextCoeff, hmk i, (monic_X_pow _).nextCoeff_mul
      (hm1.pow (k i)), (monic_X).nextCoeff_pow, hm1.nextCoeff_pow, hnc]
    simp [nextCoeff]
  have hsk : ∑ i, k i = 2 * g := by
    have : ∑ i, (Mq i).trace = (2 * g : ℚ) := by
      rw [← trace_sum, hsumq, trace_one, Fintype.card_fin]; push_cast; ring
    simp only [htr] at this
    exact_mod_cast this
  refine ⟨fun i => rootMultiplicity 1 (R i), ?_, fun i => ?_⟩
  · have : ∑ i, k i = 2 * ∑ i, rootMultiplicity 1 (R i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => hrm i)
    show ∑ i, rootMultiplicity 1 (R i) = g
    omega
  · show (Mq i).charpoly = _
    rw [hmk i, ← hrm i]
    have : m i = 2 * g - k i := by have := hdeg i; omega
    rw [this]

end


section
open OMA.S_mo_124802

theorem mk_eq_iff {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) (a b : X) :
    (QuotientAddGroup.mk' f.ker a = QuotientAddGroup.mk' f.ker b) ↔ f a = f b := by
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq,
    AddMonoidHom.mem_ker, map_add, map_neg, neg_add_eq_zero]

theorem final_thm (p g r : ℕ) (X XDual : Type) [AddCommGroup X] [AddCommGroup XDual]
    (D : PPAVDecomposition p g r X XDual) :
      Function.Bijective D.prodMap ∧
      Function.Bijective D.dualProdMap ∧
      (∃ (phiBar : ∀ i : Fin (r + 1), (X ⧸ (D.phiN i).ker) ≃+ (D.phiN i).range),
        (∀ i : Fin (r + 1), ∀ x : X,
          ((phiBar i (D.proj i x) : (D.phiN i).range) : XDual) = D.phiN i x) ∧
        (∀ x : X, D.dualProdMap (fun i => phiBar i (D.prodMap x i)) = D.phiL x)) ∧
      (∀ i : Fin (r + 1), D.endElem i * D.endElem i = D.endElem i) ∧
      (∀ i j : Fin (r + 1), i ≠ j → D.endElem j * D.endElem i = 0) ∧
      (∃ d : Fin (r + 1) → ℕ,
        (∑ i : Fin (r + 1), d i = g) ∧
        ∀ i : Fin (r + 1),
          ((D.rho (D.endElem i)).map (Int.cast : ℤ → ℚ)).charpoly =
            Polynomial.X ^ (2 * g - 2 * d i) * (Polynomial.X - 1 : Polynomial ℚ) ^ (2 * d i)) := by
  -- e_i as functions
  have hval : ∀ i x, ((D.endElem i : AddMonoid.End X) x) = D.phiL.symm (D.phiN i x) := fun _ _ => rfl
  have hsumE : ∑ i, D.endElem i = 1 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finset_sum]
    ext x
    rw [show (∑ i, (D.endElem i : AddMonoid.End X)) x = ∑ i, (D.endElem i : AddMonoid.End X) x from
      AddMonoidHom.finsetSum_apply _ _ _]
    simp only [hval, ← map_sum, D.phi_sum]
    simp
  have hsumZ : ∑ i, D.rho (D.endElem i) = 1 := by rw [← map_sum, hsumE, map_one]
  obtain ⟨hid, horth, hdim⟩ := core (fun i => D.rho (D.endElem i)) hsumZ D.G D.G_posdef
    (fun i => D.E_rosati_symm i) D.P D.P_homog D.P_nonneg D.P_eval_one D.riemann_roch
  have hidE : ∀ i, D.endElem i * D.endElem i = D.endElem i := fun i =>
    D.rho_injective (by rw [map_mul]; exact hid i)
  have horthE : ∀ i j, i ≠ j → D.endElem j * D.endElem i = 0 := fun i j hij =>
    D.rho_injective (by rw [map_mul, map_zero]; exact horth i j hij)
  set e : Fin (r + 1) → X →+ X := fun i => (D.endElem i : AddMonoid.End X) with he
  have he_def : ∀ i x, e i x = D.phiL.symm (D.phiN i x) := fun _ _ => rfl
  have hE1 : ∀ x, ∑ i, e i x = x := by
    intro x
    have := congrArg (fun f : D.EndSub => (f : AddMonoid.End X) x) hsumE
    simp only [AddSubmonoidClass.coe_finset_sum] at this
    rw [show (∑ i, (D.endElem i : AddMonoid.End X)) x = ∑ i, (D.endElem i : AddMonoid.End X) x from
      AddMonoidHom.finsetSum_apply _ _ _] at this
    exact this
  have hE2 : ∀ i x, e i (e i x) = e i x := by
    intro i x
    have := congrArg (fun f : D.EndSub => (f : AddMonoid.End X) x) (hidE i)
    exact this
  have hE3 : ∀ i j x, i ≠ j → e j (e i x) = 0 := by
    intro i j x hij
    have := congrArg (fun f : D.EndSub => (f : AddMonoid.End X) x) (horthE i j hij)
    exact this
  have hphiN : ∀ i x, D.phiN i x = D.phiL (e i x) := by
    intro i x; rw [he_def, AddEquiv.apply_symm_apply]
  have hsel : ∀ j (xs : Fin (r + 1) → X), e j (∑ i, e i (xs i)) = e j (xs j) := by
    intro j xs
    rw [map_sum, Finset.sum_eq_single j]
    · exact hE2 j (xs j)
    · intro i _ hij; exact hE3 i j (xs i) hij
    · intro h; exact absurd (Finset.mem_univ j) h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨fun i => QuotientAddGroup.quotientKerEquivRange (D.phiN i), ?_, ?_⟩,
    hidE, horthE, hdim⟩
  · -- prodMap injective
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hk : ∀ i, D.phiN i x = 0 := by
      intro i
      have := congrFun hx i
      have h2 : QuotientAddGroup.mk' (D.phiN i).ker x = QuotientAddGroup.mk' (D.phiN i).ker 0 := by
        rw [map_zero]; exact this
      rw [mk_eq_iff, map_zero] at h2
      exact h2
    have : D.phiL x = 0 := by rw [← D.phi_sum]; simp [hk]
    exact (AddEquiv.map_eq_zero_iff D.phiL).mp this
  · -- prodMap surjective
    intro y
    choose xs hxs using fun i => QuotientAddGroup.mk'_surjective (D.phiN i).ker (y i)
    refine ⟨∑ i, e i (xs i), ?_⟩
    funext j
    show QuotientAddGroup.mk' (D.phiN j).ker _ = y j
    rw [← hxs j, mk_eq_iff, hphiN, hsel, ← hphiN]
  · -- dualProdMap injective
    rw [injective_iff_map_eq_zero]
    intro y hy
    choose xs hxs using fun i => (y i).2
    have hy' : ∑ i, D.phiL (e i (xs i)) = 0 := by
      have : D.dualProdMap y = ∑ i, (y i : XDual) := rfl
      rw [this] at hy
      rw [← hy]; apply Finset.sum_congr rfl; intro i _; rw [← hphiN, hxs i]
    rw [← map_sum, AddEquiv.map_eq_zero_iff] at hy'
    funext j
    apply Subtype.ext
    rw [← hxs j, hphiN, ← hsel j xs, hy', map_zero, map_zero]
    rfl
  · -- dualProdMap surjective
    intro z
    refine ⟨fun i => ⟨D.phiN i (D.phiL.symm z), AddMonoidHom.mem_range.mpr ⟨_, rfl⟩⟩, ?_⟩
    show ∑ i, D.phiN i (D.phiL.symm z) = z
    rw [D.phi_sum, AddEquiv.apply_symm_apply]
  · intro i x
    rfl
  · intro x
    show ∑ i, D.phiN i x = D.phiL x
    exact D.phi_sum x

end
end OMA.X124802

theorem OMA.solution : type_of% @OMA.S_mo_124802.main := by
  intro p g r X XDual _ _ D
  exact OMA.X124802.final_thm p g r X XDual D
