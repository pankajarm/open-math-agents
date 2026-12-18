import OMAStatements.S_mo_164903

open OMA.S_mo_164903

private lemma poly_sq_add_sq_eq_one_const (u v : Polynomial ℝ)
    (h : u ^ 2 + v ^ 2 = 1) : u.natDegree = 0 ∧ v.natDegree = 0 := by
  by_contra hne
  have hmax : 0 < max u.natDegree v.natDegree := by
    by_contra h0
    push_neg at h0
    exact hne ⟨Nat.eq_zero_of_le_zero (le_trans (le_max_left _ _) h0),
      Nat.eq_zero_of_le_zero (le_trans (le_max_right _ _) h0)⟩
  let d := max u.natDegree v.natDegree
  have hcoeff : (u ^ 2 + v ^ 2).coeff (2 * d) = 0 := by
    rw [h, Polynomial.coeff_one]
    have h2d : 2 * d ≠ 0 := by omega
    simp [h2d]
  have hu_le : u.natDegree ≤ d := le_max_left _ _
  have hv_le : v.natDegree ≤ d := le_max_right _ _
  have hcu : (u ^ 2).coeff (2 * d) = (u.coeff d) ^ 2 := by
    rw [sq, sq, Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (d, d)]
    · rintro ⟨a, b⟩ hp hne
      simp at hp
      by_cases h1 : d < a
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hu_le h1), zero_mul]
      · have h2 : d < b := by
          by_contra h2
          exact hne (Prod.ext (by omega) (by omega))
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hu_le h2), mul_zero]
    · intro hmem
      exfalso
      apply hmem
      simp; omega
  have hcv : (v ^ 2).coeff (2 * d) = (v.coeff d) ^ 2 := by
    rw [sq, sq, Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (d, d)]
    · rintro ⟨a, b⟩ hp hne
      simp at hp
      by_cases h1 : d < a
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hv_le h1), zero_mul]
      · have h2 : d < b := by
          by_contra h2
          exact hne (Prod.ext (by omega) (by omega))
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hv_le h2), mul_zero]
    · intro hmem
      exfalso
      apply hmem
      simp; omega
  rw [Polynomial.coeff_add, hcu, hcv] at hcoeff
  have hsum_pos : 0 < (u.coeff d) ^ 2 + (v.coeff d) ^ 2 := by
    rcases le_total u.natDegree v.natDegree with huv | hvu
    · have hd : d = v.natDegree := max_eq_right huv
      have hv0 : v ≠ 0 := by intro hv; rw [hv, Polynomial.natDegree_zero] at hd; omega
      have hlc : v.coeff d ≠ 0 := by rw [hd]; exact Polynomial.leadingCoeff_ne_zero.mpr hv0
      positivity
    · have hd : d = u.natDegree := max_eq_left hvu
      have hu0 : u ≠ 0 := by intro hu; rw [hu, Polynomial.natDegree_zero] at hd; omega
      have hlc : u.coeff d ≠ 0 := by rw [hd]; exact Polynomial.leadingCoeff_ne_zero.mpr hu0
      positivity
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_164903.main) := by
  intro hmain
  let f : ℂ → ℝ := fun z => ‖z‖ - 1
  have hF_eq : zeroSet f = Metric.sphere (0 : ℂ) 1 := by
    ext z
    simp [zeroSet, f, Metric.mem_sphere, dist_zero_right, sub_eq_zero]
  have hp0 : (1 : ℂ) ∈ zeroSet f := by simp [zeroSet, f]
  have hγ_mem : ∀ t : ℝ, Complex.exp (↑(Real.pi * t) * Complex.I) ∈ zeroSet f := by
    intro t
    change ‖Complex.exp (↑(Real.pi * t) * Complex.I)‖ - 1 = 0
    rw [Complex.norm_exp_ofReal_mul_I, sub_self]
  have hp1_cc : (-1 : ℂ) ∈ connectedComponentIn (zeroSet f) 1 := by
    have hcont : Continuous (fun t : ℝ => Complex.exp (↑(Real.pi * t) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
    have hconn : IsConnected ((fun t : ℝ => Complex.exp (↑(Real.pi * t) * Complex.I)) '' Set.Icc 0 1) :=
      isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1) |>.image _ hcont.continuousOn
    have hsub : ((fun t : ℝ => Complex.exp (↑(Real.pi * t) * Complex.I)) '' Set.Icc 0 1) ⊆ zeroSet f := by
      rintro _ ⟨t, _, rfl⟩
      exact hγ_mem t
    have h1_mem : (1 : ℂ) ∈ (fun t : ℝ => Complex.exp (↑(Real.pi * t) * Complex.I)) '' Set.Icc 0 1 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have hm1_mem : (-1 : ℂ) ∈ (fun t : ℝ => Complex.exp (↑(Real.pi * t) * Complex.I)) '' Set.Icc 0 1 :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [Complex.exp_pi_mul_I]⟩
    exact hconn.isPreconnected.subset_connectedComponentIn h1_mem hsub hm1_mem
  obtain ⟨u, v, huv_interp, huv_min⟩ := hmain f 1 (-1) hp0 hp1_cc
  -- Step 1: maxError (zeroSet f) u v > 0
  have hpos : 0 < maxError (zeroSet f) u v := by
    have hex_not : ∃ t ∈ Set.Icc (0 : ℝ) 1, point u v t ∉ zeroSet f := by
      by_contra hall
      push_neg at hall
      have hpoly : u ^ 2 + v ^ 2 = 1 := by
        apply Polynomial.eq_of_infinite_eval_eq (u ^ 2 + v ^ 2) 1
        refine (Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1)).mono fun t ht => ?_
        have hmem := hall t ht
        rw [hF_eq, Metric.mem_sphere, dist_zero_right] at hmem
        have hsq : Complex.normSq (point u v t) = 1 := by
          rw [Complex.normSq_eq_norm_sq, hmem, one_pow]
        simp only [point, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
          add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add] at hsq
        simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one]
        change Polynomial.eval t u ^ 2 + Polynomial.eval t v ^ 2 = 1
        rw [sq, sq]
        exact hsq
      obtain ⟨hu0, hv0⟩ := poly_sq_add_sq_eq_one_const u v hpoly
      have hu_eq : u.eval 0 = u.eval 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hu0]; simp
      have hv_eq : v.eval 0 = v.eval 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hv0]; simp
      have hp_eq : point u v 0 = point u v 1 := by simp [point, hu_eq, hv_eq]
      rw [huv_interp.1, huv_interp.2] at hp_eq
      norm_num at hp_eq
    obtain ⟨t₀, ht₀, ht₀_not⟩ := hex_not
    have hclosed : IsClosed (zeroSet f) := hF_eq ▸ Metric.isClosed_sphere
    have hdist_pos : 0 < Metric.infDist (point u v t₀) (zeroSet f) := by
      rw [← hclosed.notMem_iff_infDist_pos ⟨1, hp0⟩]
      exact ht₀_not
    have hcont_d : Continuous (fun t => Metric.infDist (point u v t) (zeroSet f)) :=
      (Metric.continuous_infDist_pt (zeroSet f)).comp
        ((Complex.continuous_ofReal.comp u.continuous).add
          ((Complex.continuous_ofReal.comp v.continuous).mul continuous_const))
    have hbdd : BddAbove ((fun t => Metric.infDist (point u v t) (zeroSet f)) '' Set.Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image hcont_d).bddAbove
    exact lt_of_lt_of_le hdist_pos (le_csSup hbdd ⟨t₀, ht₀, rfl⟩)
  -- Step 2: By Weierstrass approximation, construct a, b interpolating 1 and -1 with maxError < hpos
  let ε := maxError (zeroSet f) u v
  have hε : 0 < ε / 5 := by linarith
  let g₁ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t => Real.cos (Real.pi * t.1),
      Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)⟩
  let g₂ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t => Real.sin (Real.pi * t.1),
      Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)⟩
  obtain ⟨a₀, ha₀⟩ := exists_polynomial_near_continuousMap 0 1 g₁ (ε / 5) hε
  obtain ⟨b₀, hb₀⟩ := exists_polynomial_near_continuousMap 0 1 g₂ (ε / 5) hε
  have ha₀' : ∀ t ∈ Set.Icc (0 : ℝ) 1, |a₀.eval t - Real.cos (Real.pi * t)| < ε / 5 := by
    intro t ht
    have h := ContinuousMap.norm_coe_le_norm (a₀.toContinuousMapOn (Set.Icc 0 1) - g₁) ⟨t, ht⟩
    have hlt := lt_of_le_of_lt h ha₀
    simpa [g₁, Real.norm_eq_abs] using hlt
  have hb₀' : ∀ t ∈ Set.Icc (0 : ℝ) 1, |b₀.eval t - Real.sin (Real.pi * t)| < ε / 5 := by
    intro t ht
    have h := ContinuousMap.norm_coe_le_norm (b₀.toContinuousMapOn (Set.Icc 0 1) - g₂) ⟨t, ht⟩
    have hlt := lt_of_le_of_lt h hb₀
    simpa [g₂, Real.norm_eq_abs] using hlt
  let a : Polynomial ℝ :=
    a₀ + (1 - Polynomial.X) * Polynomial.C (1 - a₀.eval 0) +
      Polynomial.X * Polynomial.C (-1 - a₀.eval 1)
  let b : Polynomial ℝ :=
    b₀ + (1 - Polynomial.X) * Polynomial.C (-b₀.eval 0) +
      Polynomial.X * Polynomial.C (-b₀.eval 1)
  have hab_interp : Interpolates a b 1 (-1) := by
    constructor <;> (apply Complex.ext <;> simp [point, a, b])
  have hab_err : maxError (zeroSet f) a b ≤ 4 * ε / 5 := by
    apply csSup_le
    · exact ⟨Metric.infDist (point a b 0) (zeroSet f), 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      have h1 : Metric.infDist (point a b t) (zeroSet f) ≤
          dist (point a b t) (Complex.exp (↑(Real.pi * t) * Complex.I)) :=
        Metric.infDist_le_dist_of_mem (hγ_mem t)
      have ha_t : |a.eval t - Real.cos (Real.pi * t)| ≤ 2 * ε / 5 := by
        have h0 := ha₀' 0 ⟨le_rfl, zero_le_one⟩
        have h1' := ha₀' 1 ⟨zero_le_one, le_rfl⟩
        have ht' := ha₀' t ht
        simp only [mul_zero, Real.cos_zero, mul_one, Real.cos_pi] at h0 h1'
        have hdiff : a.eval t - Real.cos (Real.pi * t) =
            (a₀.eval t - Real.cos (Real.pi * t)) +
            (1 - t) * (1 - a₀.eval 0) + t * (-1 - a₀.eval 1) := by
          simp [a]; ring
        rw [hdiff]
        have ht0 : 0 ≤ t := ht.1
        have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        calc |(a₀.eval t - Real.cos (Real.pi * t)) + (1 - t) * (1 - a₀.eval 0) + t * (-1 - a₀.eval 1)|
            ≤ |a₀.eval t - Real.cos (Real.pi * t)| + |(1 - t) * (1 - a₀.eval 0)| + |t * (-1 - a₀.eval 1)| := by
              linarith [abs_add_le ((a₀.eval t - Real.cos (Real.pi * t)) + (1 - t) * (1 - a₀.eval 0))
                (t * (-1 - a₀.eval 1)),
                abs_add_le (a₀.eval t - Real.cos (Real.pi * t)) ((1 - t) * (1 - a₀.eval 0))]
          _ = |a₀.eval t - Real.cos (Real.pi * t)| + (1 - t) * |a₀.eval 0 - 1| + t * |a₀.eval 1 - (-1)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0,
                abs_sub_comm 1 (a₀.eval 0), abs_sub_comm (-1) (a₀.eval 1)]
          _ ≤ ε / 5 + (1 - t) * (ε / 5) + t * (ε / 5) := by
              nlinarith [le_of_lt ht', le_of_lt h0, le_of_lt h1', ht0, ht1]
          _ = 2 * ε / 5 := by ring
      have hb_t : |b.eval t - Real.sin (Real.pi * t)| ≤ 2 * ε / 5 := by
        have h0 := hb₀' 0 ⟨le_rfl, zero_le_one⟩
        have h1' := hb₀' 1 ⟨zero_le_one, le_rfl⟩
        have ht' := hb₀' t ht
        simp only [mul_zero, Real.sin_zero, sub_zero, mul_one, Real.sin_pi] at h0 h1'
        have hdiff : b.eval t - Real.sin (Real.pi * t) =
            (b₀.eval t - Real.sin (Real.pi * t)) +
            (1 - t) * (-b₀.eval 0) + t * (-b₀.eval 1) := by
          simp [b]; ring
        rw [hdiff]
        have ht0 : 0 ≤ t := ht.1
        have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        calc |(b₀.eval t - Real.sin (Real.pi * t)) + (1 - t) * (-b₀.eval 0) + t * (-b₀.eval 1)|
            ≤ |b₀.eval t - Real.sin (Real.pi * t)| + |(1 - t) * (-b₀.eval 0)| + |t * (-b₀.eval 1)| := by
              linarith [abs_add_le ((b₀.eval t - Real.sin (Real.pi * t)) + (1 - t) * (-b₀.eval 0))
                (t * (-b₀.eval 1)),
                abs_add_le (b₀.eval t - Real.sin (Real.pi * t)) ((1 - t) * (-b₀.eval 0))]
          _ = |b₀.eval t - Real.sin (Real.pi * t)| + (1 - t) * |b₀.eval 0| + t * |b₀.eval 1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0, abs_neg, abs_neg]
          _ ≤ ε / 5 + (1 - t) * (ε / 5) + t * (ε / 5) := by
              nlinarith [le_of_lt ht', le_of_lt h0, le_of_lt h1', ht0, ht1]
          _ = 2 * ε / 5 := by ring
      have h2 : dist (point a b t) (Complex.exp (↑(Real.pi * t) * Complex.I)) ≤ 4 * ε / 5 := by
        rw [Complex.dist_eq]
        have hdiff : point a b t - Complex.exp (↑(Real.pi * t) * Complex.I) =
            ↑(a.eval t - Real.cos (Real.pi * t)) + ↑(b.eval t - Real.sin (Real.pi * t)) * Complex.I := by
          apply Complex.ext
          · simp only [point, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero,
              Complex.exp_ofReal_mul_I_re]
            ring
          · simp only [point, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
              Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one, add_zero, zero_add,
              Complex.exp_ofReal_mul_I_im]
        rw [hdiff]
        calc ‖(↑(a.eval t - Real.cos (Real.pi * t)) : ℂ) + ↑(b.eval t - Real.sin (Real.pi * t)) * Complex.I‖
            ≤ ‖(↑(a.eval t - Real.cos (Real.pi * t)) : ℂ)‖ +
              ‖(↑(b.eval t - Real.sin (Real.pi * t)) : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |a.eval t - Real.cos (Real.pi * t)| + |b.eval t - Real.sin (Real.pi * t)| := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ 2 * ε / 5 + 2 * ε / 5 := add_le_add ha_t hb_t
          _ = 4 * ε / 5 := by ring
      exact h1.trans h2
  have hle := huv_min a b hab_interp
  linarith
