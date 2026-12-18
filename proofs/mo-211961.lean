import OMAStatements.S_mo_211961

namespace OMA.S_mo_211961_Proof

open OMA.S_mo_211961

/-! ### Part 1 & 2: Determinant invariant on `O(2n)/U(n)` and `O/U` -/

private lemma det_realify_eq_one (n : ℕ) (M : U n) : (realify n M.1).det = 1 := by
  let A : Matrix (Fin n) (Fin n) ℂ := (M.1.map Complex.re).map Complex.ofReal
  let B : Matrix (Fin n) (Fin n) ℂ := (M.1.map Complex.im).map Complex.ofReal
  let R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := (realify n M.1).map Complex.ofReal
  let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 1 1 (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))
      ((-Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ))
  let Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 1 ((-Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ))
      1 (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))
  have hPQ : P * Q = (2 : ℂ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) := by
    dsimp [P, Q]
    rw [Matrix.fromBlocks_multiply]
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.one_apply] <;> split_ifs <;> ring
  have hPdet_ne : P.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hPQ
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h1
    exact pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0) h1.symm
  have hR_eq : R = Matrix.fromBlocks A (-B) B A := by
    ext i j
    cases i <;> cases j <;> simp [R, A, B, realify, Matrix.fromBlocks]
  have hconj : R * P = P * Matrix.fromBlocks (A - Complex.I • B) 0 0 (A + Complex.I • B) := by
    rw [hR_eq]
    dsimp [P]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1 <;> ext i j <;> simp <;> ring_nf <;> simp [Complex.I_sq]
  have hdet_C : R.det = (A - Complex.I • B).det * (A + Complex.I • B).det := by
    have h1 := congrArg Matrix.det hconj
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁] at h1
    exact mul_left_cancel₀ hPdet_ne (by linear_combination h1)
  have hplus : A + Complex.I • B = M.1 := by
    ext i j
    simp only [A, B, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [mul_comm, Complex.re_add_im]
  have hminus : A - Complex.I • B = M.1.map star := by
    ext i j
    simp only [A, B, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.star_def]
    apply Complex.ext <;> simp
  have hdet_M : (M.1.map star).det * M.1.det = 1 := by
    have hunit : M.1 * star M.1 = 1 := Matrix.mem_unitaryGroup_iff.mp M.2
    have h1 := congrArg Matrix.det hunit
    rw [Matrix.det_mul, Matrix.det_one] at h1
    have hstar : (star M.1).det = (M.1.map star).det := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose, Matrix.transpose_map,
        Matrix.det_transpose]
    rw [hstar] at h1
    rw [mul_comm]
    exact h1
  have hdet_R : (R.det : ℂ) = ((realify n M.1).det : ℂ) := by
    dsimp [R]
    rw [show (realify n M.1).map Complex.ofReal = Complex.ofRealHom.mapMatrix (realify n M.1) from rfl,
      ← RingHom.map_det]
    rfl
  rw [hplus, hminus, hdet_M] at hdet_C
  rw [hdet_R] at hdet_C
  exact Complex.ofReal_injective (by simpa using hdet_C)

private lemma det_stabMatrix (n : ℕ) (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (stabMatrix n A).det = A.det := by
  let e : (Fin (n + 1) ⊕ Fin (n + 1)) ≃ (Fin n ⊕ Fin n) ⊕ Fin 2 :=
    { toFun := fun
        | Sum.inl i => Fin.lastCases (Sum.inr 0) (fun i' => Sum.inl (Sum.inl i')) i
        | Sum.inr i => Fin.lastCases (Sum.inr 1) (fun i' => Sum.inl (Sum.inr i')) i
      invFun := fun
        | Sum.inl (Sum.inl i') => Sum.inl i'.castSucc
        | Sum.inl (Sum.inr i') => Sum.inr i'.castSucc
        | Sum.inr 0 => Sum.inl (Fin.last n)
        | Sum.inr 1 => Sum.inr (Fin.last n)
      left_inv := fun x => by
        rcases x with i | i
        · refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp
        · refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp
      right_inv := fun x => by
        rcases x with (i' | i') | k
        · simp
        · simp
        · fin_cases k <;> simp }
  have hreindex : Matrix.reindex e e (stabMatrix n A) = Matrix.fromBlocks A 0 0 1 := by
    ext x y
    rcases x with (i' | i') | k <;> rcases y with (j' | j') | l
    · simp [e, stabMatrix]
    · simp [e, stabMatrix]
    · fin_cases l <;> simp [e, stabMatrix]
    · simp [e, stabMatrix]
    · simp [e, stabMatrix]
    · fin_cases l <;> simp [e, stabMatrix]
    · fin_cases k <;> simp [e, stabMatrix]
    · fin_cases k <;> simp [e, stabMatrix]
    · fin_cases k <;> fin_cases l <;> simp [e, stabMatrix]
  rw [← Matrix.det_reindex_self e (stabMatrix n A), hreindex, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one]

private lemma det_orthogonal_pos_or_neg (n : ℕ) (A : O n) : A.1.det = 1 ∨ A.1.det = -1 := by
  have h := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp A.2)
  rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.det_transpose, Matrix.det_one] at h
  exact sq_eq_one_iff.mp (by rw [sq]; exact h)

private lemma continuous_det_sign (n : ℕ) :
    Continuous (fun A : O n => decide (0 < A.1.det)) := by
  rw [continuous_discrete_rng]
  intro b
  have hdet : Continuous (fun A : O n => A.1.det) := by
    have hfun : (fun A : O n => A.1.det) =
        fun A : O n => ∑ σ : Equiv.Perm (Fin n ⊕ Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n ⊕ Fin n, A.1 (σ i) i := by
      ext A; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hfun]
    exact continuous_finsetSum _ fun σ _ =>
      continuous_const.mul (continuous_finsetProd _ fun i _ =>
        (continuous_apply i).comp ((continuous_apply (σ i)).comp continuous_subtype_val))
  cases b
  · have heq : (fun A : O n => decide (0 < A.1.det)) ⁻¹' {false} =
        (fun A : O n => A.1.det) ⁻¹' Set.Iio 0 := by
      ext A
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not, Set.mem_Iio]
      rcases det_orthogonal_pos_or_neg n A with h | h <;> rw [h] <;> norm_num
    rw [heq]
    exact isOpen_Iio.preimage hdet
  · have heq : (fun A : O n => decide (0 < A.1.det)) ⁻¹' {true} =
        (fun A : O n => A.1.det) ⁻¹' Set.Ioi 0 := by
      ext A
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_Ioi]
    rw [heq]
    exact isOpen_Ioi.preimage hdet

private noncomputable def ouDetSign (n : ℕ) : C(OU n, Bool) :=
  ⟨Quot.lift (fun A : O n => decide (0 < A.1.det)) (by
    intro A B h
    rcases h with ⟨M, hM⟩
    have hdet : B.1.det = A.1.det := by
      rw [← hM, Matrix.det_mul, det_realify_eq_one n M, mul_one]
    rw [hdet]),
   continuous_coinduced_dom.mpr (continuous_det_sign n)⟩

private noncomputable def bottOUDetSign : C(BottOU, Bool) :=
  ⟨Quot.lift (fun p : Σ n : ℕ, O n => decide (0 < p.2.1.det)) (by
    intro p q h
    cases h with
    | step A B h =>
      have hdet : B.1.det = A.1.det := by rw [← h, det_stabMatrix]
      rw [hdet]
    | rightU A B M h =>
      have hdet : B.1.det = A.1.det := by rw [← h, Matrix.det_mul, det_realify_eq_one _ M, mul_one]
      rw [hdet]),
   continuous_coinduced_dom.mpr (continuous_sigma (fun n => continuous_det_sign n))⟩

private def flipO (n : ℕ) (hn : 1 ≤ n) : O n :=
  ⟨Matrix.diagonal (fun i : Fin n ⊕ Fin n => if i = Sum.inl ⟨0, hn⟩ then (-1 : ℝ) else 1), by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases h0 : i = Sum.inl ⟨0, hn⟩ <;> simp [Matrix.mul_diagonal, h0]
    · simp [Matrix.mul_diagonal, hij]⟩

private lemma det_flipO (n : ℕ) (hn : 1 ≤ n) : (flipO n hn).1.det = -1 := by
  dsimp [flipO]
  rw [Matrix.det_diagonal, Finset.prod_eq_single (Sum.inl ⟨0, hn⟩)]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma ne_connectedComponents_of_continuous_bool {X : Type*} [TopologicalSpace X]
    (f : C(X, Bool)) {x y : X} (h : f x ≠ f y) :
    ConnectedComponents.mk x ≠ ConnectedComponents.mk y := by
  intro heq
  apply h
  have hconn : IsPreconnected (connectedComponent x) := isPreconnected_connectedComponent
  have himg : IsPreconnected (f '' connectedComponent x) := hconn.image f f.continuous.continuousOn
  have hy : y ∈ connectedComponent x := by
    have hcc : connectedComponent x = connectedComponent y := ConnectedComponents.coe_eq_coe.mp heq
    rw [hcc]
    exact mem_connectedComponent
  exact himg.subsingleton ⟨x, mem_connectedComponent, rfl⟩ ⟨y, hy, rfl⟩

private lemma not_homotopic_const_of_ne_bool {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (f : C(Y, Bool)) {a b : X} (h : f (g a) ≠ f (g b)) (y : Y) :
    ¬ ContinuousMap.Homotopic g (ContinuousMap.const X y) := by
  rintro ⟨H⟩
  have hconst : ∀ x : X, f (g x) = f y := by
    intro x
    let γ : C(unitInterval, Bool) :=
      ⟨fun t => f (H (t, x)), f.continuous.comp (H.continuous.comp (Continuous.prodMk_left x))⟩
    have himg : IsPreconnected (γ '' Set.univ) :=
      isPreconnected_univ.image γ γ.continuous.continuousOn
    have h01 := himg.subsingleton ⟨0, Set.mem_univ _, rfl⟩ ⟨1, Set.mem_univ _, rfl⟩
    simpa [γ, H.map_zero_left, H.map_one_left] using h01
  exact h ((hconst a).trans (hconst b).symm)

private lemma part1 (n : ℕ) (hn : 1 ≤ n) :
    (∃ A B : O n,
      ConnectedComponents.mk (quotMap n A) ≠ ConnectedComponents.mk (quotMap n B)) ∧
    (∀ y : OU n, ¬ ContinuousMap.Homotopic (quotMap n) (ContinuousMap.const (O n) y)) := by
  let A : O n := 1
  let B : O n := flipO n hn
  have hne : ouDetSign n (quotMap n A) ≠ ouDetSign n (quotMap n B) := by
    change decide (0 < (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).det) ≠
      decide (0 < (flipO n hn).1.det)
    rw [Matrix.det_one, det_flipO n hn]
    norm_num
  exact ⟨⟨A, B, ne_connectedComponents_of_continuous_bool (ouDetSign n) hne⟩,
    fun y => not_homotopic_const_of_ne_bool (quotMap n) (ouDetSign n) hne y⟩

private lemma part2 :
    (∃ x y : BottO,
      ConnectedComponents.mk (bottQuotMap x) ≠ ConnectedComponents.mk (bottQuotMap y)) ∧
    (∀ y : BottOU, ¬ ContinuousMap.Homotopic bottQuotMap (ContinuousMap.const BottO y)) := by
  let x : BottO := Quot.mk stabRel ⟨1, (1 : O 1)⟩
  let y : BottO := Quot.mk stabRel ⟨1, flipO 1 le_rfl⟩
  have hne : bottOUDetSign (bottQuotMap x) ≠ bottOUDetSign (bottQuotMap y) := by
    change decide (0 < (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).det) ≠
      decide (0 < (flipO 1 le_rfl).1.det)
    rw [Matrix.det_one, det_flipO 1 le_rfl]
    norm_num
  exact ⟨⟨x, y, ne_connectedComponents_of_continuous_bool bottOUDetSign hne⟩,
    fun z => not_homotopic_const_of_ne_bool bottQuotMap bottOUDetSign hne z⟩

/-! ### Part 3: `Sp(1)/U(1) ≃ₜ S²` via the Hopf map -/

private lemma quat_mul_re (x y : Quaternion ℝ) :
    (x * y).re = x.re * y.re - x.imI * y.imI - x.imJ * y.imJ - x.imK * y.imK := by
  simp

private lemma quat_mul_imI (x y : Quaternion ℝ) :
    (x * y).imI = x.re * y.imI + x.imI * y.re + x.imJ * y.imK - x.imK * y.imJ := by
  simp

private lemma quat_mul_imJ (x y : Quaternion ℝ) :
    (x * y).imJ = x.re * y.imJ - x.imI * y.imK + x.imJ * y.re + x.imK * y.imI := by
  simp

private lemma quat_mul_imK (x y : Quaternion ℝ) :
    (x * y).imK = x.re * y.imK + x.imI * y.imJ - x.imJ * y.imI + x.imK * y.re := by
  simp

private lemma quat_mul_star_eq_one_iff (q : Quaternion ℝ) :
    q * star q = 1 ↔ q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
  constructor
  · intro h
    have hre : (q * star q).re = 1 := congrArg QuaternionAlgebra.re h
    rw [quat_mul_re] at hre
    simp at hre
    nlinarith
  · intro h
    ext
    · change (q * star q).re = 1; rw [quat_mul_re]; simp; nlinarith
    · change (q * star q).imI = 0; rw [quat_mul_imI]; simp; nlinarith
    · change (q * star q).imJ = 0; rw [quat_mul_imJ]; simp; nlinarith
    · change (q * star q).imK = 0; rw [quat_mul_imK]; simp; nlinarith

private lemma quat_star_mul_eq_one {q : Quaternion ℝ} (hq : q * star q = 1) :
    star q * q = 1 := by
  have h := (quat_mul_star_eq_one_iff q).mp hq
  ext
  · change (star q * q).re = 1; rw [quat_mul_re]; simp; nlinarith
  · change (star q * q).imI = 0; rw [quat_mul_imI]; simp; nlinarith
  · change (star q * q).imJ = 0; rw [quat_mul_imJ]; simp; nlinarith
  · change (star q * q).imK = 0; rw [quat_mul_imK]; simp; nlinarith

private lemma hopfVal_formula (q : Quaternion ℝ) :
    hopfVal q = ⟨0, q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2,
      2 * (q.imI * q.imJ + q.re * q.imK), 2 * (q.imI * q.imK - q.re * q.imJ)⟩ := by
  unfold hopfVal
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  change q * qi * star q = _
  ext
  · rw [quat_mul_re, quat_mul_re, quat_mul_imI, quat_mul_imJ, quat_mul_imK]
    simp [qi]; ring
  · rw [quat_mul_imI, quat_mul_re, quat_mul_imI, quat_mul_imJ, quat_mul_imK]
    simp [qi]; ring
  · rw [quat_mul_imJ, quat_mul_re, quat_mul_imI, quat_mul_imJ, quat_mul_imK]
    simp [qi]; ring
  · rw [quat_mul_imK, quat_mul_re, quat_mul_imI, quat_mul_imJ, quat_mul_imK]
    simp [qi]; ring

private lemma hopfVal_pure_unit (q : Sp1) :
    (hopfVal q.1).re = 0 ∧ hopfVal q.1 * star (hopfVal q.1) = 1 := by
  have hq := (quat_mul_star_eq_one_iff q.1).mp q.2
  constructor
  · rw [hopfVal_formula]
  · rw [quat_mul_star_eq_one_iff, hopfVal_formula]
    dsimp only
    nlinarith

private lemma hopfVal_mul_U1 (p : Sp1) (u : U1) : hopfVal (p.1 * u.1) = hopfVal p.1 := by
  have hu := (quat_mul_star_eq_one_iff u.1).mp u.2.1
  have huj := u.2.2.1
  have huk := u.2.2.2
  rw [huj, huk] at hu
  rw [hopfVal_formula, hopfVal_formula]
  ext
  · rfl
  · dsimp only; rw [quat_mul_re, quat_mul_imI, quat_mul_imJ, quat_mul_imK, huj, huk]
    linear_combination (p.1.re ^ 2 + p.1.imI ^ 2 - p.1.imJ ^ 2 - p.1.imK ^ 2) * hu
  · dsimp only; rw [quat_mul_re, quat_mul_imI, quat_mul_imJ, quat_mul_imK, huj, huk]
    linear_combination 2 * (p.1.imI * p.1.imJ + p.1.re * p.1.imK) * hu
  · dsimp only; rw [quat_mul_re, quat_mul_imI, quat_mul_imJ, quat_mul_imK, huj, huk]
    linear_combination 2 * (p.1.imI * p.1.imK - p.1.re * p.1.imJ) * hu

private lemma hopfVal_eq_iff (p q : Sp1) : hopfVal p.1 = hopfVal q.1 ↔ sp1Rel p q := by
  constructor
  · intro h
    let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
    let u : Quaternion ℝ := star p.1 * q.1
    have hp_star : star p.1 * p.1 = 1 := quat_star_mul_eq_one p.2
    have hu_unit : u * star u = 1 := by
      dsimp [u]
      rw [star_mul, star_star, mul_assoc, ← mul_assoc q.1, q.2, one_mul, hp_star]
    have hpu : p.1 * u = q.1 := by
      dsimp [u]
      rw [← mul_assoc, p.2, one_mul]
    have hcomm : u * qi = qi * u := by
      have h1 : u * qi * star u = qi := by
        have h' : p.1 * qi * star p.1 = q.1 * qi * star q.1 := h
        calc u * qi * star u
            = star p.1 * (q.1 * qi * star q.1) * p.1 := by
              dsimp [u]; rw [star_mul, star_star]; simp [mul_assoc]
          _ = star p.1 * (p.1 * qi * star p.1) * p.1 := by rw [← h']
          _ = (star p.1 * p.1) * qi * (star p.1 * p.1) := by simp [mul_assoc]
          _ = qi := by rw [hp_star, one_mul, mul_one]
      calc u * qi = u * qi * (star u * u) := by
            rw [quat_star_mul_eq_one hu_unit, mul_one]
        _ = (u * qi * star u) * u := by simp [mul_assoc]
        _ = qi * u := by rw [h1]
    have huj : u.imJ = 0 := by
      have hK := congrArg QuaternionAlgebra.imK hcomm
      rw [quat_mul_imK u qi, quat_mul_imK qi u] at hK
      simp [qi] at hK
      linarith
    have huk : u.imK = 0 := by
      have hJ := congrArg QuaternionAlgebra.imJ hcomm
      rw [quat_mul_imJ u qi, quat_mul_imJ qi u] at hJ
      simp [qi] at hJ
      linarith
    exact ⟨⟨u, hu_unit, huj, huk⟩, hpu⟩
  · rintro ⟨u, hu⟩
    rw [← hu]
    exact (hopfVal_mul_U1 p u).symm

private lemma hopfVal_surjective (v : PureUnitQuat) : ∃ q : Sp1, hopfVal q.1 = v.1 := by
  have hv_re : v.1.re = 0 := v.2.1
  have hv_norm : v.1.imI ^ 2 + v.1.imJ ^ 2 + v.1.imK ^ 2 = 1 := by
    have h := (quat_mul_star_eq_one_iff v.1).mp v.2.2
    rw [hv_re] at h
    nlinarith
  by_cases hx : v.1.imI = -1
  · have hy : v.1.imJ = 0 := by nlinarith
    have hz : v.1.imK = 0 := by nlinarith
    let q0 : Quaternion ℝ := ⟨0, 0, 1, 0⟩
    refine ⟨⟨q0, by rw [quat_mul_star_eq_one_iff]; dsimp [q0]; norm_num⟩, ?_⟩
    rw [hopfVal_formula]
    ext <;> simp [q0, hv_re, hx, hy, hz]
  · have hpos : 0 < (1 + v.1.imI) / 2 := by
      have hge : -1 ≤ v.1.imI := by nlinarith
      have hgt : -1 < v.1.imI := lt_of_le_of_ne hge (Ne.symm hx)
      linarith
    let r : ℝ := Real.sqrt ((1 + v.1.imI) / 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hr_sq : r ^ 2 = (1 + v.1.imI) / 2 := Real.sq_sqrt (le_of_lt hpos)
    let q : Quaternion ℝ := ⟨r, 0, -v.1.imK / (2 * r), v.1.imJ / (2 * r)⟩
    have hq_unit : q * star q = 1 := by
      rw [quat_mul_star_eq_one_iff]
      dsimp [q]
      field_simp [hr_ne]
      nlinarith
    refine ⟨⟨q, hq_unit⟩, ?_⟩
    rw [hopfVal_formula]
    ext
    · dsimp [q]; rw [hv_re]
    · dsimp [q]; field_simp [hr_ne]; nlinarith
    · dsimp [q]; field_simp [hr_ne]; ring
    · dsimp [q]; field_simp [hr_ne]; ring

private lemma compactSpace_sp1 : CompactSpace Sp1 := by
  have hclosed : IsClosed {q : Quaternion ℝ | q * star q = 1} :=
    isClosed_eq (continuous_id.mul continuous_star) continuous_const
  have hsub : {q : Quaternion ℝ | q * star q = 1} ⊆ Metric.closedBall (0 : Quaternion ℝ) 1 := by
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right]
    have hns : q.normSq = 1 := by
      have h1 : q.normSq = (q * star q).re := by
        rw [quat_mul_re]
        simp [Quaternion.normSq]
      rw [h1, hq]
      rfl
    have hnorm : ‖q‖ = Real.sqrt q.normSq := rfl
    rw [hnorm, hns, Real.sqrt_one]
  exact isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : Quaternion ℝ) 1).of_isClosed_subset hclosed hsub)

private lemma part3 :
    ∃ e : Sp1ModU1 ≃ₜ PureUnitQuat, ∀ q : Sp1, (e (sp1QuotMap q)).1 = hopfVal q.1 := by
  have : CompactSpace Sp1 := compactSpace_sp1
  have : CompactSpace Sp1ModU1 :=
    ⟨by
      have h := isCompact_univ.image sp1QuotMap.continuous
      have hsurj : Function.Surjective sp1QuotMap := Quot.exists_rep
      rwa [Set.image_univ, Set.range_eq_univ.mpr hsurj] at h⟩
  have : T2Space PureUnitQuat :=
    inferInstanceAs (T2Space {v : Quaternion ℝ // v.re = 0 ∧ v * star v = 1})
  let f : Sp1ModU1 → PureUnitQuat :=
    Quot.lift (fun q : Sp1 => ⟨hopfVal q.1, hopfVal_pure_unit q⟩)
      (fun p q h => Subtype.ext ((hopfVal_eq_iff p q).mpr h))
  have hf_cont : Continuous f := by
    apply continuous_coinduced_dom.mpr
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val.mul continuous_const).mul
      (continuous_star.comp continuous_subtype_val))
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y h
      obtain ⟨p, rfl⟩ := Quot.exists_rep x
      obtain ⟨q, rfl⟩ := Quot.exists_rep y
      exact Quot.sound ((hopfVal_eq_iff p q).mp (congrArg Subtype.val h))
    · intro v
      obtain ⟨q, hq⟩ := hopfVal_surjective v
      exact ⟨Quot.mk sp1Rel q, Subtype.ext hq⟩
  let e : Sp1ModU1 ≃ₜ PureUnitQuat :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont
  exact ⟨e, fun q => rfl⟩

end OMA.S_mo_211961_Proof

theorem OMA.solution : type_of% @OMA.S_mo_211961.main :=
  ⟨OMA.S_mo_211961_Proof.part1, OMA.S_mo_211961_Proof.part2, OMA.S_mo_211961_Proof.part3⟩
