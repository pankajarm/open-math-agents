import OMAStatements.S_mo_380895

namespace OMA_mo_380895

open OMA.S_mo_380895

-- Part 1: Classical complex Möbius isometry & Szegő recurrence

private lemma complex_denom_ne_zero {α z : ℂ} (hα : Complex.normSq α < 1) (hz : Complex.normSq z ≤ 1) :
    1 - star α * z ≠ 0 := by
  intro h
  have h1 : star α * z = 1 := sub_eq_zero.mp h |>.symm
  have hns : Complex.normSq (star α * z) = 1 := by rw [h1, Complex.normSq_one]
  rw [map_mul, Complex.star_def, Complex.normSq_conj] at hns
  have hα0 : 0 ≤ Complex.normSq α := Complex.normSq_nonneg α
  have hz0 : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
  nlinarith

private lemma complexMobius_hyperbolic {α z : ℂ} (hα : Complex.normSq α < 1) (hz : Complex.normSq z ≤ 1) :
    1 - Complex.normSq (complexMobius α z) =
      (1 - Complex.normSq α) * (1 - Complex.normSq z) / Complex.normSq (1 - star α * z) := by
  have hd : 1 - star α * z ≠ 0 := complex_denom_ne_zero hα hz
  have hdns : Complex.normSq (1 - star α * z) ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr hd)
  unfold complexMobius
  rw [map_div₀, eq_div_iff hdns, sub_mul, one_mul, div_mul_cancel₀ _ hdns]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma complexMobius_inv {α z : ℂ} (hα : Complex.normSq α < 1) (hz : Complex.normSq z ≤ 1) :
    complexMobius (-α) (complexMobius α z) = z := by
  have hd : 1 - star α * z ≠ 0 := complex_denom_ne_zero hα hz
  have h1α : (1 : ℂ) - star α * α ≠ 0 := by
    have hmul : star α * α = ((Complex.normSq α : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    rw [hmul]
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hd2 : 1 - star (-α) * complexMobius α z ≠ 0 := by
    unfold complexMobius
    have hEq : 1 - star (-α) * ((z - α) / (1 - star α * z)) =
        (1 - star α * α) / (1 - star α * z) := by
      rw [star_neg, eq_div_iff hd, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hd]
      ring
    rw [hEq]
    exact div_ne_zero h1α hd
  unfold complexMobius at hd2 ⊢
  rw [star_neg] at hd2 ⊢
  rw [div_eq_iff hd2]
  apply mul_right_cancel₀ hd
  rw [sub_mul, div_mul_cancel₀ _ hd, mul_assoc, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hd]
  ring

private lemma szego_J_identity (α : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    Complex.normSq (szegoPhi α (n + 1) z) -
      Complex.normSq (szegoPhi.szegoPhiStar α (n + 1) z) =
    (1 - Complex.normSq (α n)) *
      (Complex.normSq (z * szegoPhi α n z) -
        Complex.normSq (szegoPhi.szegoPhiStar α n z)) := by
  simp only [szegoPhi, szegoPhi.szegoPhiStar, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma szego_unit_circle (α : ℕ → ℂ) (n : ℕ) (z : ℂ) (hz : Complex.normSq z = 1) :
    Complex.normSq (szegoPhi α n z) = Complex.normSq (szegoPhi.szegoPhiStar α n z) := by
  induction n with
  | zero => simp [szegoPhi, szegoPhi.szegoPhiStar]
  | succ n ih =>
    have hJ := szego_J_identity α n z
    rw [map_mul, hz, one_mul, ih, sub_self, mul_zero, sub_eq_zero] at hJ
    exact hJ

-- Part 2: Quaternionic Möbius isometry on 𝔻₄ ⊂ ℍ

private lemma quat_denom_ne_zero {α q : Quaternion ℝ} (hα : α ∈ quatBall4) (hq : Quaternion.normSq q ≤ 1) :
    1 - star α * q ≠ 0 := by
  intro h
  have h1 : star α * q = 1 := (sub_eq_zero.mp h).symm
  have hns : Quaternion.normSq (star α * q) = 1 := by rw [h1, map_one]
  rw [map_mul, Quaternion.normSq_star] at hns
  have hα0 : 0 ≤ Quaternion.normSq α := Quaternion.normSq_nonneg
  have hq0 : 0 ≤ Quaternion.normSq q := Quaternion.normSq_nonneg
  change Quaternion.normSq α < 1 at hα
  nlinarith

private lemma q1_re : QuaternionAlgebra.re (1 : Quaternion ℝ) = 1 := rfl
private lemma q1_imI : QuaternionAlgebra.imI (1 : Quaternion ℝ) = 0 := rfl
private lemma q1_imJ : QuaternionAlgebra.imJ (1 : Quaternion ℝ) = 0 := rfl
private lemma q1_imK : QuaternionAlgebra.imK (1 : Quaternion ℝ) = 0 := rfl
private lemma q0_re : QuaternionAlgebra.re (0 : Quaternion ℝ) = 0 := rfl

private lemma quatMobius_hyperbolic {α q : Quaternion ℝ} (hα : α ∈ quatBall4) (hq : Quaternion.normSq q ≤ 1) :
    1 - Quaternion.normSq (quatMobius α q) =
      (1 - Quaternion.normSq α) * (1 - Quaternion.normSq q) /
        Quaternion.normSq (1 - star α * q) := by
  have hd : 1 - star α * q ≠ 0 := quat_denom_ne_zero hα hq
  have hdns : Quaternion.normSq (1 - star α * q) ≠ 0 := Quaternion.normSq_ne_zero.mpr hd
  unfold quatMobius
  rw [map_mul, map_inv₀]
  rw [← div_eq_mul_inv]
  field_simp [hdns]
  simp [Quaternion.normSq_def', q1_re, q1_imI, q1_imJ, q1_imK]
  ring

private lemma quatMobius_inv {α q : Quaternion ℝ} (hα : α ∈ quatBall4) (hq : Quaternion.normSq q ≤ 1) :
    quatMobius (-α) (quatMobius α q) = q := by
  have hd : 1 - star α * q ≠ 0 := quat_denom_ne_zero hα hq
  have h1α_pos : (0 : ℝ) < 1 - Quaternion.normSq α := sub_pos.mpr hα
  have h1α_ne : ((1 - Quaternion.normSq α : ℝ) : Quaternion ℝ) ≠ 0 := by
    intro h
    have hre := congrArg QuaternionAlgebra.re h
    simp [q1_re, q0_re] at hre
    linarith
  have hstar_mul : star α * α = ((Quaternion.normSq α : ℝ) : Quaternion ℝ) := by
    set r : ℝ := Quaternion.normSq α
    have hr : (r : Quaternion ℝ) = ⟨r, 0, 0, 0⟩ := rfl
    rw [hr]; ext <;> (simp [r, Quaternion.normSq_def']; ring)
  have hmul_star : α * star α = ((Quaternion.normSq α : ℝ) : Quaternion ℝ) := by
    set r : ℝ := Quaternion.normSq α
    have hr : (r : Quaternion ℝ) = ⟨r, 0, 0, 0⟩ := rfl
    rw [hr]; ext <;> (simp [r, Quaternion.normSq_def']; ring)
  set d := 1 - star α * q
  have hnum : quatMobius α q - (-α) = ((1 - Quaternion.normSq α : ℝ) : Quaternion ℝ) * q * d⁻¹ := by
    unfold quatMobius
    rw [sub_neg_eq_add]
    have hα_eq : α = α * d * d⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hd, mul_one]
    conv => lhs; rhs; rw [hα_eq]
    rw [← add_mul]
    congr 1
    calc (q - α) + α * (1 - star α * q)
      _ = q - α + α - α * (star α * q) := by rw [mul_sub, mul_one, ← add_sub_assoc]
      _ = q - (α * star α) * q := by rw [sub_add_cancel, mul_assoc]
      _ = (1 - ((Quaternion.normSq α : ℝ) : Quaternion ℝ)) * q := by rw [hmul_star, sub_mul, one_mul]
      _ = ((1 - Quaternion.normSq α : ℝ) : Quaternion ℝ) * q := by simp
  have hden : 1 - star (-α) * quatMobius α q = ((1 - Quaternion.normSq α : ℝ) : Quaternion ℝ) * d⁻¹ := by
    unfold quatMobius
    have hsn : star (-α) = -star α := by ext <;> simp
    have hneg_add : 1 - star (-α) * ((q - α) * d⁻¹) = 1 + star α * ((q - α) * d⁻¹) := by
      rw [hsn]; ext <;> (simp; ring)
    rw [hneg_add]
    have h1_eq : (1 : Quaternion ℝ) = d * d⁻¹ := (mul_inv_cancel₀ hd).symm
    conv => lhs; lhs; rw [h1_eq]
    rw [← mul_assoc, ← add_mul]
    congr 1
    calc (1 - star α * q) + star α * (q - α)
      _ = 1 - star α * q + star α * q - star α * α := by rw [mul_sub, ← add_sub_assoc]
      _ = 1 - ((Quaternion.normSq α : ℝ) : Quaternion ℝ) := by rw [sub_add_cancel, hstar_mul]
      _ = ((1 - Quaternion.normSq α : ℝ) : Quaternion ℝ) := by simp
  change (quatMobius α q - -α) * (1 - star (-α) * quatMobius α q)⁻¹ = q
  rw [hnum, hden, mul_inv_rev, inv_inv]
  have hcomm : ((1 - Quaternion.normSq α : ℝ) : Quaternion ℝ) * q =
      q * ((1 - Quaternion.normSq α : ℝ) : Quaternion ℝ) := by
    ext <;> (simp [q1_re, q1_imI, q1_imJ, q1_imK]; ring)
  calc ((1 - Quaternion.normSq α : ℝ) : Quaternion ℝ) * q * d⁻¹ *
        (d * (((1 - Quaternion.normSq α : ℝ) : Quaternion ℝ))⁻¹)
    _ = ((1 - Quaternion.normSq α : ℝ) : Quaternion ℝ) * q * (d⁻¹ * d) *
          (((1 - Quaternion.normSq α : ℝ) : Quaternion ℝ))⁻¹ := by simp only [mul_assoc]
    _ = q * ((1 - Quaternion.normSq α : ℝ) : Quaternion ℝ) *
          (((1 - Quaternion.normSq α : ℝ) : Quaternion ℝ))⁻¹ := by
          rw [inv_mul_cancel₀ hd, mul_one, hcomm]
    _ = q := by rw [mul_assoc, mul_inv_cancel₀ h1α_ne, mul_one]

private lemma quatMobius_preserves (α q : Quaternion ℝ) (hα : α ∈ quatBall4) :
    (q ∈ quatBall4 → quatMobius α q ∈ quatBall4) ∧
    (q ∈ quatSphere3 → quatMobius α q ∈ quatSphere3) := by
  constructor
  · intro hq
    have hhyp := quatMobius_hyperbolic hα (le_of_lt hq)
    have h1α : 0 < 1 - Quaternion.normSq α := sub_pos.mpr hα
    have h1q : 0 < 1 - Quaternion.normSq q := sub_pos.mpr hq
    have hdn : 0 < Quaternion.normSq (1 - star α * q) :=
      lt_of_le_of_ne Quaternion.normSq_nonneg
        (Ne.symm (Quaternion.normSq_ne_zero.mpr (quat_denom_ne_zero hα (le_of_lt hq))))
    have hpos : 0 < 1 - Quaternion.normSq (quatMobius α q) := by
      rw [hhyp]; positivity
    change Quaternion.normSq (quatMobius α q) < 1
    linarith
  · intro hq
    have hhyp := quatMobius_hyperbolic hα (le_of_eq hq)
    change Quaternion.normSq q = 1 at hq
    rw [hq, sub_self, mul_zero, zero_div] at hhyp
    change Quaternion.normSq (quatMobius α q) = 1
    linarith

private lemma quatSchurCompose_preserves (α : ℕ → Quaternion ℝ) (hα : ∀ n, α n ∈ quatBall4) :
    ∀ n q,
      (q ∈ quatBall4 → quatSchurCompose α n q ∈ quatBall4) ∧
      (q ∈ quatSphere3 → quatSchurCompose α n q ∈ quatSphere3) := by
  intro n
  induction n with
  | zero => intro q; exact ⟨id, id⟩
  | succ n ih =>
    intro q
    exact ⟨fun hq => (quatMobius_preserves (α n) _ (hα n)).1 ((ih q).1 hq),
           fun hq => (quatMobius_preserves (α n) _ (hα n)).2 ((ih q).2 hq)⟩

-- Part 3 & 4b: Non-uniqueness of probability measures on S² ⊆ S³

private def qI : Quaternion ℝ := ⟨0, 1, 0, 0⟩
private def qJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩

private lemma qI_sq : qI ^ 2 = -1 := by
  rw [sq]; ext <;> (simp; try simp [qI]; rfl)

private lemma qJ_sq : qJ ^ 2 = -1 := by
  rw [sq]; ext <;> (simp; try simp [qJ]; rfl)

private lemma star_qI : star qI = -qI := by
  ext <;> (simp; try simp [qI])

private lemma star_qJ : star qJ = -qJ := by
  ext <;> (simp; try simp [qJ])

private noncomputable def symmMeasure {S : Set (Quaternion ℝ)} (u : Quaternion ℝ)
    (hu : u ∈ S) (hnu : -u ∈ S) : DiscreteProbOn S where
  n := 2
  pts := ![u, -u]
  w := ![1 / 2, 1 / 2]
  hpts k := by
    fin_cases k
    · exact hu
    · exact hnu
  hw_nn k := by fin_cases k <;> norm_num
  hw_sum := by simp [Fin.sum_univ_two]; norm_num

private lemma expect_symm_pow {S : Set (Quaternion ℝ)} (u : Quaternion ℝ)
    (hu : u ∈ S) (hnu : -u ∈ S) (hsq : u ^ 2 = -1) (n : ℕ) :
    expect (symmMeasure u hu hnu) (fun q => q ^ n) =
      if Even n then (-1 : Quaternion ℝ) ^ (n / 2) else 0 := by
  unfold expect symmMeasure
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k) := ⟨k, rfl⟩
    rw [if_pos hev]
    have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv]
    have hpow : u ^ (k + k) = (-1 : Quaternion ℝ) ^ k := by
      rw [← two_mul, pow_mul, hsq]
    have hnsq : (-u) ^ 2 = u ^ 2 := by rw [sq, sq]; ext <;> simp
    have hnpow : (-u) ^ (k + k) = (-1 : Quaternion ℝ) ^ k := by
      rw [← two_mul, pow_mul, hnsq, hsq]
    rw [hpow, hnpow, ← add_smul]
    norm_num
  · have hodd : ¬ Even (2 * k + 1) := by
      rintro ⟨m, hm⟩; omega
    rw [if_neg hodd]
    have hnsq : (-u) ^ 2 = u ^ 2 := by rw [sq, sq]; ext <;> simp
    have hnpow : (-u) ^ (2 * k + 1) = -(u ^ (2 * k + 1)) := by
      rw [pow_succ, pow_mul, hnsq, ← pow_mul, pow_succ]
      ext <;> (simp; ring)
    rw [hnpow, smul_neg, add_neg_cancel]

private lemma expect_symm_star_pow {S : Set (Quaternion ℝ)} (u : Quaternion ℝ)
    (hu : u ∈ S) (hnu : -u ∈ S) (hsq : u ^ 2 = -1) (hstar : star u = -u) (n : ℕ) :
    expect (symmMeasure u hu hnu) (fun q => (star q) ^ n) =
      if Even n then (-1 : Quaternion ℝ) ^ (n / 2) else 0 := by
  have hEq : expect (symmMeasure u hu hnu) (fun q => (star q) ^ n) =
      expect (symmMeasure u hu hnu) (fun q => q ^ n) := by
    unfold expect symmMeasure
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsn : star (-u) = u := by
      have : star (-u) = -star u := by ext <;> simp
      rw [this, hstar, neg_neg]
    rw [hstar, hsn, add_comm]
  rw [hEq, expect_symm_pow u hu hnu hsq n]

private lemma qI_normSq : Quaternion.normSq qI = 1 := by
  rw [Quaternion.normSq_def']; simp [qI]

private lemma qJ_normSq : Quaternion.normSq qJ = 1 := by
  rw [Quaternion.normSq_def']; simp [qJ]

private lemma nonuniqueness_on_sphere2 :
    ∃ ν₁ ν₂ : DiscreteProbOn quatSphere2,
      (∀ n : ℕ, expect ν₁ (fun q => q ^ n) = expect ν₂ (fun q => q ^ n)) ∧
      (∀ n : ℕ, expect ν₁ (fun q => (star q) ^ n) = expect ν₂ (fun q => (star q) ^ n)) ∧
      expect ν₁ (fun q => q.imI ^ 2) ≠ expect ν₂ (fun q => q.imI ^ 2) := by
  have hI : qI ∈ quatSphere2 := ⟨rfl, qI_normSq⟩
  have hnI : -qI ∈ quatSphere2 := by
    change (-qI).imK = 0 ∧ Quaternion.normSq (-qI) = 1
    rw [Quaternion.normSq_neg]
    exact ⟨by change -qI.imK = 0; simp [qI], qI_normSq⟩
  have hJ : qJ ∈ quatSphere2 := ⟨rfl, qJ_normSq⟩
  have hnJ : -qJ ∈ quatSphere2 := by
    change (-qJ).imK = 0 ∧ Quaternion.normSq (-qJ) = 1
    rw [Quaternion.normSq_neg]
    exact ⟨by change -qJ.imK = 0; simp [qJ], qJ_normSq⟩
  refine ⟨symmMeasure qI hI hnI, symmMeasure qJ hJ hnJ, ?_, ?_, ?_⟩
  · intro n
    rw [expect_symm_pow qI hI hnI qI_sq n, expect_symm_pow qJ hJ hnJ qJ_sq n]
  · intro n
    rw [expect_symm_star_pow qI hI hnI qI_sq star_qI n,
        expect_symm_star_pow qJ hJ hnJ qJ_sq star_qJ n]
  · unfold expect symmMeasure
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    have h1 : (-qI).imI = -1 := by change -qI.imI = -1; simp [qI]
    have h2 : (-qJ).imI = 0 := by change -qJ.imI = 0; simp [qJ]
    rw [h1, h2]
    norm_num [qI, qJ]

private lemma nonuniqueness_on_sphere3 :
    ∃ μ₁ μ₂ : DiscreteProbOn quatSphere3,
      (∀ n : ℕ, expect μ₁ (fun q => q ^ n) = expect μ₂ (fun q => q ^ n)) ∧
      (∀ n : ℕ, expect μ₁ (fun q => (star q) ^ n) = expect μ₂ (fun q => (star q) ^ n)) ∧
      expect μ₁ (fun q => q.imI ^ 2) ≠ expect μ₂ (fun q => q.imI ^ 2) := by
  have hI : qI ∈ quatSphere3 := qI_normSq
  have hnI : -qI ∈ quatSphere3 := by
    change Quaternion.normSq (-qI) = 1
    rw [Quaternion.normSq_neg]; exact qI_normSq
  have hJ : qJ ∈ quatSphere3 := qJ_normSq
  have hnJ : -qJ ∈ quatSphere3 := by
    change Quaternion.normSq (-qJ) = 1
    rw [Quaternion.normSq_neg]; exact qJ_normSq
  refine ⟨symmMeasure qI hI hnI, symmMeasure qJ hJ hnJ, ?_, ?_, ?_⟩
  · intro n
    rw [expect_symm_pow qI hI hnI qI_sq n, expect_symm_pow qJ hJ hnJ qJ_sq n]
  · intro n
    rw [expect_symm_star_pow qI hI hnI qI_sq star_qI n,
        expect_symm_star_pow qJ hJ hnJ qJ_sq star_qJ n]
  · unfold expect symmMeasure
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    have h1 : (-qI).imI = -1 := by change -qI.imI = -1; simp [qI]
    have h2 : (-qJ).imI = 0 := by change -qJ.imI = 0; simp [qJ]
    rw [h1, h2]
    norm_num [qI, qJ]

-- Part 4a: Rudin–Bergman automorphism on 𝔹² ⊂ ℂ²

private lemma c2_cauchy_schwarz (z a : Fin 2 → ℂ) :
    Complex.normSq (c2Inner z a) ≤ c2NormSq z * c2NormSq a := by
  unfold c2Inner c2NormSq
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg ((z 0).re * (a 1).re - (z 0).im * (a 1).im - (z 1).re * (a 0).re + (z 1).im * (a 0).im),
    sq_nonneg ((z 0).re * (a 1).im + (z 0).im * (a 1).re - (z 1).re * (a 0).im - (z 1).im * (a 0).re)]

private lemma c2_denom_ne_zero {a z : Fin 2 → ℂ} (ha : a ∈ complexBall2) (hz : c2NormSq z ≤ 1) :
    (1 : ℂ) - c2Inner z a ≠ 0 := by
  intro h
  have h1 : c2Inner z a = 1 := (sub_eq_zero.mp h).symm
  have hcs := c2_cauchy_schwarz z a
  rw [h1, Complex.normSq_one] at hcs
  have ha0 : 0 ≤ c2NormSq a := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hz0 : 0 ≤ c2NormSq z := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  change c2NormSq a < 1 at ha
  nlinarith

private lemma bergmanAut_props (a z : Fin 2 → ℂ) (ha : a ∈ complexBall2) (hz : c2NormSq z ≤ 1) :
    (1 : ℂ) - c2Inner z a ≠ 0 ∧
    1 - c2NormSq (bergmanAut a z) =
      (1 - c2NormSq a) * (1 - c2NormSq z) / Complex.normSq ((1 : ℂ) - c2Inner z a) ∧
    (z ∈ complexBall2 → bergmanAut a z ∈ complexBall2) ∧
    (z ∈ complexSphere3 → bergmanAut a z ∈ complexSphere3) ∧
    bergmanAut a (bergmanAut a z) = z := by
  have hd : (1 : ℂ) - c2Inner z a ≠ 0 := c2_denom_ne_zero ha hz
  have hdns : Complex.normSq ((1 : ℂ) - c2Inner z a) ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr hd)
  set s : ℝ := Real.sqrt (1 - c2NormSq a)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr ha)
  have hs_sq : s ^ 2 = 1 - c2NormSq a := Real.sq_sqrt (le_of_lt (sub_pos.mpr ha))
  have h1s_pos : (0 : ℝ) < 1 + s := by linarith
  have h1s_ne : ((1 + s : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt h1s_pos
  have ha_sq : c2NormSq a = 1 - s ^ 2 := by linarith
  have hhyp : 1 - c2NormSq (bergmanAut a z) =
      (1 - c2NormSq a) * (1 - c2NormSq z) / Complex.normSq ((1 : ℂ) - c2Inner z a) := by
    change 1 - (Complex.normSq (bergmanAut a z 0) + Complex.normSq (bergmanAut a z 1)) =
      (1 - c2NormSq a) * (1 - c2NormSq z) / Complex.normSq ((1 : ℂ) - c2Inner z a)
    dsimp only [bergmanAut]
    simp only [map_div₀]
    rw [← add_div]
    field_simp [hdns]
    set p : ℂ := c2Inner z a
    set c : ℂ := (1 : ℂ) - p / ((1 + s : ℝ) : ℂ)
    have hnum_sum :
        Complex.normSq (c * a 0 - (s : ℂ) * z 0) + Complex.normSq (c * a 1 - (s : ℂ) * z 1) =
        Complex.normSq c * c2NormSq a - 2 * s * (c * star p).re + s ^ 2 * c2NormSq z := by
      unfold c2NormSq
      have hre : (c * star p).re =
          (c * a 0 * star (z 0)).re + (c * a 1 * star (z 1)).re := by
        have hp : star p = a 0 * star (z 0) + a 1 * star (z 1) := by
          simp [p, c2Inner, mul_comm]
        rw [hp, mul_add, Complex.add_re, mul_assoc, mul_assoc]
      rw [hre]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hnum_sum, ha_sq]
    have hc_re : c.re = 1 - p.re / (1 + s) := by
      dsimp only [c]
      rw [Complex.sub_re, Complex.one_re, Complex.div_ofReal_re]
    have hc_im : c.im = -p.im / (1 + s) := by
      dsimp only [c]
      rw [Complex.sub_im, Complex.one_im, zero_sub, Complex.div_ofReal_im, neg_div]
    have hcs_re : (c * star p).re = p.re - (p.re ^ 2 + p.im ^ 2) / (1 + s) := by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, hc_re, hc_im]
      field_simp [ne_of_gt h1s_pos]
      ring
    have hcnorm : Complex.normSq c = (1 - p.re / (1 + s)) ^ 2 + (-p.im / (1 + s)) ^ 2 := by
      rw [Complex.normSq_apply, hc_re, hc_im]; ring
    have hdnorm : Complex.normSq ((1 : ℂ) - p) = (1 - p.re) ^ 2 + p.im ^ 2 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      ring
    rw [hcs_re, hcnorm, hdnorm]
    have h1s_neR : (1 + s : ℝ) ≠ 0 := ne_of_gt h1s_pos
    field_simp [h1s_neR]
    ring
  have hball : z ∈ complexBall2 → bergmanAut a z ∈ complexBall2 := by
    intro hz'
    have h1a : 0 < 1 - c2NormSq a := sub_pos.mpr ha
    have h1z : 0 < 1 - c2NormSq z := sub_pos.mpr hz'
    have hdn : 0 < Complex.normSq ((1 : ℂ) - c2Inner z a) := Complex.normSq_pos.mpr hd
    have hpos : 0 < 1 - c2NormSq (bergmanAut a z) := by rw [hhyp]; positivity
    change c2NormSq (bergmanAut a z) < 1
    linarith
  have hsphere : z ∈ complexSphere3 → bergmanAut a z ∈ complexSphere3 := by
    intro hz'
    change c2NormSq z = 1 at hz'
    have hhyp' := hhyp
    rw [hz', sub_self, mul_zero, zero_div] at hhyp'
    change c2NormSq (bergmanAut a z) = 1
    linarith
  have hinv : bergmanAut a (bergmanAut a z) = z := by
    set p : ℂ := c2Inner z a
    set denom : ℂ := (1 : ℂ) - p
    set c : ℂ := (1 : ℂ) - p / ((1 + s : ℝ) : ℂ)
    have ha_inner : c2Inner a a = ((c2NormSq a : ℝ) : ℂ) := by
      unfold c2Inner c2NormSq
      rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj]
      push_cast; rfl
    have ha_sqC : ((c2NormSq a : ℝ) : ℂ) = 1 - (s : ℂ) ^ 2 := by
      rw [ha_sq]; push_cast; rfl
    have hinner_w : c2Inner (bergmanAut a z) a = (((c2NormSq a : ℝ) : ℂ) - p) / denom := by
      unfold c2Inner bergmanAut
      simp only [div_mul_eq_mul_div, ← add_div]
      congr 1
      have h1 : (c * a 0 - (s : ℂ) * z 0) * star (a 0) + (c * a 1 - (s : ℂ) * z 1) * star (a 1) =
          c * c2Inner a a - (s : ℂ) * p := by
        dsimp only [p]; unfold c2Inner; ring
      rw [h1, ha_inner, ha_sqC]
      dsimp only [c]
      field_simp [h1s_ne]
      push_cast
      ring
    have hdenom' : (1 : ℂ) - c2Inner (bergmanAut a z) a = (s : ℂ) ^ 2 / denom := by
      rw [hinner_w, ha_sqC]
      field_simp [hd]
      ring
    have hc' : (1 : ℂ) - c2Inner (bergmanAut a z) a / ((1 + s : ℝ) : ℂ) = (s : ℂ) * c / denom := by
      rw [hinner_w, ha_sqC]
      dsimp only [c]
      field_simp [hd, h1s_ne]
      push_cast
      ring
    set w := bergmanAut a z
    funext j
    change (((1 : ℂ) - c2Inner w a / ((1 + s : ℝ) : ℂ)) * a j - (s : ℂ) * w j) /
      ((1 : ℂ) - c2Inner w a) = z j
    rw [hc', hdenom']
    have hwj : w j = (c * a j - (s : ℂ) * z j) / denom := rfl
    rw [hwj]
    have hs_neC : (s : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hs_pos
    field_simp [hd, hs_neC]
    ring
  exact ⟨hd, hhyp, hball, hsphere, hinv⟩

-- Part 4b: quatMobius restricts to 𝔻₃ and S² = ∂𝔻₃

private lemma quatMobius_imK_zero {α q : Quaternion ℝ} (hα : α.imK = 0) (hq : q.imK = 0) :
    (quatMobius α q).imK = 0 := by
  unfold quatMobius
  rw [Quaternion.inv_def, Algebra.smul_def, ← mul_assoc, ← Algebra.commutes, mul_assoc, ← Algebra.smul_def]
  change (Quaternion.normSq (1 - star α * q))⁻¹ * ((q - α) * star (1 - star α * q)).imK = 0
  have himK : ((q - α) * star (1 - star α * q)).imK = 0 := by
    simp [hα, hq, q1_re, q1_imI, q1_imJ, q1_imK]
    ring
  rw [himK, mul_zero]

private lemma quatMobius_preserves_ball3 (α q : Quaternion ℝ) (hα : α ∈ quatBall3) :
    (q ∈ quatBall3 → quatMobius α q ∈ quatBall3) ∧
    (q ∈ quatSphere2 → quatMobius α q ∈ quatSphere2) := by
  exact ⟨fun hq => ⟨quatMobius_imK_zero hα.1 hq.1, (quatMobius_preserves α q hα.2).1 hq.2⟩,
         fun hq => ⟨quatMobius_imK_zero hα.1 hq.1, (quatMobius_preserves α q hα.2).2 hq.2⟩⟩

end OMA_mo_380895

theorem OMA.solution : type_of% @OMA.S_mo_380895.main :=
  ⟨⟨fun α z hα hz =>
      ⟨OMA_mo_380895.complex_denom_ne_zero hα hz,
       OMA_mo_380895.complexMobius_hyperbolic hα hz,
       OMA_mo_380895.complexMobius_inv hα hz,
       by
         have hneg : Complex.normSq (-α) < 1 := by simpa using hα
         have := OMA_mo_380895.complexMobius_inv hneg hz
         simpa using this⟩,
    OMA_mo_380895.szego_J_identity,
    OMA_mo_380895.szego_unit_circle⟩,
   ⟨fun α q hα hq =>
      ⟨OMA_mo_380895.quat_denom_ne_zero hα hq,
       OMA_mo_380895.quatMobius_hyperbolic hα hq,
       OMA_mo_380895.quatMobius_inv hα hq,
       by
         have hneg : -α ∈ OMA.S_mo_380895.quatBall4 := by
           change Quaternion.normSq (-α) < 1
           rw [Quaternion.normSq_neg]
           exact hα
         have := OMA_mo_380895.quatMobius_inv hneg hq
         simpa using this⟩,
    OMA_mo_380895.quatSchurCompose_preserves⟩,
   OMA_mo_380895.nonuniqueness_on_sphere3,
   OMA_mo_380895.bergmanAut_props,
   ⟨OMA_mo_380895.quatMobius_preserves_ball3,
    OMA_mo_380895.nonuniqueness_on_sphere2⟩⟩
