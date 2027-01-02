import OMAStatements.S_mo_335458_c2

open Matrix
namespace OMA.S_mo_335458_c2

/-! ### Part 1: Exact adjoint character formula `adChar g = ‖trace g‖ ^ 2 - 1` -/

private def skewMat (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | Xᴴ = -X}
  add_mem' := by
    intro X Y hX hY
    show (X + Y)ᴴ = -(X + Y)
    rw [conjTranspose_add, hX, hY, neg_add]
  zero_mem' := by simp
  smul_mem' := by
    intro c X hX
    show (c • X)ᴴ = -(c • X)
    rw [conjTranspose_smul, hX]
    simp

private def AdU {n : ℕ} (g : specialUnitaryGroup (Fin n) ℂ) : skewMat n →ₗ[ℝ] skewMat n where
  toFun X := ⟨(g : Matrix (Fin n) (Fin n) ℂ) * X.1 * star (g : Matrix (Fin n) (Fin n) ℂ), by
    show ((g : Matrix (Fin n) (Fin n) ℂ) * X.1 * star (g : Matrix (Fin n) (Fin n) ℂ))ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, star_eq_conjTranspose,
      conjTranspose_conjTranspose, X.2]
    simp [Matrix.mul_assoc]⟩
  map_add' X Y := by
    apply Subtype.ext
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    apply Subtype.ext
    simp

private def AdM {n : ℕ} (g : specialUnitaryGroup (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun X := (g : Matrix (Fin n) (Fin n) ℂ) * X * star (g : Matrix (Fin n) (Fin n) ℂ)
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

private noncomputable def matEquivSkewProd (n : ℕ) :
    (skewMat n × skewMat n) ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun p := p.1.1 + Complex.I • p.2.1
  invFun Z :=
    (⟨(1 / 2 : ℂ) • (Z - Zᴴ), by
        show ((1 / 2 : ℂ) • (Z - Zᴴ))ᴴ = -((1 / 2 : ℂ) • (Z - Zᴴ))
        rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
        ext i j
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul,
          RCLike.star_def, map_div₀, map_one, map_ofNat]
        ring⟩,
     ⟨(-(1 / 2 : ℂ) * Complex.I) • (Z + Zᴴ), by
        show ((-(1 / 2 : ℂ) * Complex.I) • (Z + Zᴴ))ᴴ =
          -((-(1 / 2 : ℂ) * Complex.I) • (Z + Zᴴ))
        rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
        ext i j
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul,
          RCLike.star_def, map_mul, map_neg, map_div₀, map_one, map_ofNat, Complex.conj_I]
        ring⟩)
  map_add' p q := by simp [smul_add, add_assoc, add_left_comm]
  map_smul' c p := by
    ext i j
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.real_smul, RingHom.id_apply]
    ring
  left_inv p := by
    rcases p with ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩
    have hX' : Xᴴ = -X := hX
    have hY' : Yᴴ = -Y := hY
    apply Prod.ext <;> apply Subtype.ext <;> ext i j
    · simp only [conjTranspose_add, conjTranspose_smul, hX', hY', Matrix.smul_apply,
        Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul,
        RCLike.star_def, Complex.conj_I]
      ring
    · simp only [conjTranspose_add, conjTranspose_smul, hX', hY', Matrix.smul_apply,
        Matrix.add_apply, Matrix.neg_apply, smul_eq_mul, RCLike.star_def, Complex.conj_I]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (-(Y i j)) * hI
  right_inv Z := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-(1 / 2 : ℂ) * (Z i j + Zᴴ i j)) * hI

private lemma matEquivSkewProd_conj {n : ℕ} (g : specialUnitaryGroup (Fin n) ℂ) :
    (matEquivSkewProd n).conj ((AdU g).prodMap (AdU g)) = AdM g := by
  apply LinearMap.ext
  intro Z
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hmap : ∀ p : skewMat n × skewMat n,
      matEquivSkewProd n (((AdU g).prodMap (AdU g)) p) = AdM g (matEquivSkewProd n p) := by
    rintro ⟨X, Y⟩
    simp only [matEquivSkewProd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.prodMap_apply, AdU, AdM, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hmap, LinearEquiv.apply_symm_apply]

private lemma skewMat_trace_re {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Zᴴ = -Z) :
    Z.trace.re = 0 := by
  have htr : Zᴴ.trace = (-Z).trace := congrArg Matrix.trace hZ
  rw [trace_conjTranspose, trace_neg] at htr
  have hre := congrArg Complex.re htr
  simp only [RCLike.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

private noncomputable def skewEquivSuProd (n : ℕ) (hn : 1 ≤ n) :
    (su n × ℝ) ≃ₗ[ℝ] skewMat n where
  toFun p := ⟨p.1.1 + ((p.2 : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ), by
    show (p.1.1 + ((p.2 : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ = _
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one, p.1.2.1]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, one_apply, smul_eq_mul,
      RCLike.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring⟩
  invFun Z :=
    (⟨Z.1 - (Z.1.trace / (n : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ), by
        have hre := skewMat_trace_re Z.2
        have htr_eq : Z.1.trace = (Z.1.trace.im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [hre]
        refine ⟨?_, ?_⟩
        · rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Z.2, htr_eq]
          ext i j
          simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, one_apply, smul_eq_mul,
            RCLike.star_def, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]
          ring
        · have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
            div_mul_cancel₀ _ hnC, sub_self]⟩,
     Z.1.trace.im / (n : ℝ))
  map_add' p q := by
    apply Subtype.ext
    ext i j
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Matrix.add_apply, Matrix.smul_apply,
      one_apply, smul_eq_mul, Complex.ofReal_add]
    ring
  map_smul' c p := by
    apply Subtype.ext
    ext i j
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, Matrix.add_apply,
      Matrix.smul_apply, one_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul,
      RingHom.id_apply]
    ring
  left_inv p := by
    rcases p with ⟨⟨X, hX1, hX2⟩, t⟩
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htr : (X + ((t : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)).trace =
        (n : ℂ) * ((t : ℂ) * Complex.I) := by
      rw [trace_add, hX2, zero_add, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      ring
    apply Prod.ext
    · apply Subtype.ext
      simp only [htr, mul_div_cancel_left₀ _ hnC, add_sub_cancel_right]
    · simp only [htr]
      have him : ((n : ℂ) * ((t : ℂ) * Complex.I)).im = (n : ℝ) * t := by
        simp [Complex.mul_im, Complex.mul_re]
      rw [him, mul_div_cancel_left₀ _ hnR]
  right_inv Z := by
    apply Subtype.ext
    have hre := skewMat_trace_re Z.2
    have htr_eq : Z.1.trace = (Z.1.trace.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    have hcoeff : ((Z.1.trace.im / (n : ℝ) : ℝ) : ℂ) * Complex.I = Z.1.trace / (n : ℂ) := by
      conv_rhs => rw [htr_eq]
      push_cast
      ring
    change Z.1 - (Z.1.trace / (n : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) +
      (((Z.1.trace.im / (n : ℝ) : ℝ) : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) = Z.1
    rw [hcoeff, sub_add_cancel]

private lemma skewEquivSuProd_conj {n : ℕ} (hn : 1 ≤ n) (g : specialUnitaryGroup (Fin n) ℂ) :
    (skewEquivSuProd n hn).conj ((Ad g).prodMap LinearMap.id) = AdU g := by
  apply LinearMap.ext
  intro Z
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hmap : ∀ p : su n × ℝ,
      skewEquivSuProd n hn (((Ad g).prodMap LinearMap.id) p) = AdU g (skewEquivSuProd n hn p) := by
    rintro ⟨X, t⟩
    apply Subtype.ext
    simp only [skewEquivSuProd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.prodMap_apply, LinearMap.id_apply, Ad, AdU, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [mem_unitaryGroup_iff.mp g.2.1]
  rw [hmap, LinearEquiv.apply_symm_apply]

private def matEquivReal (n : ℕ) : (Fin n × Fin n × Bool → ℝ) ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun f := Matrix.of fun i j => ⟨f (i, j, false), f (i, j, true)⟩
  invFun M := fun p => if p.2.2 then (M p.1 p.2.1).im else (M p.1 p.2.1).re
  map_add' f g := by
    ext i j
    apply Complex.ext <;> simp
  map_smul' c f := by
    ext i j
    apply Complex.ext <;> simp [Complex.real_smul]
  left_inv f := by
    funext ⟨i, j, b⟩
    cases b <;> simp
  right_inv M := by
    ext i j
    simp

private lemma trace_AdM (n : ℕ) (g : specialUnitaryGroup (Fin n) ℂ) :
    LinearMap.trace ℝ (Matrix (Fin n) (Fin n) ℂ) (AdM g) =
      2 * ‖(g : Matrix (Fin n) (Fin n) ℂ).trace‖ ^ 2 := by
  rw [← LinearMap.trace_conj' (AdM g) (matEquivReal n).symm,
    LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n × Fin n × Bool))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_symm]
  simp_rw [Fintype.sum_prod_type]
  have hterm : ∀ (i j : Fin n),
      ∑ b : Bool,
        (matEquivReal n).symm (AdM g (matEquivReal n (Pi.single (i, j, b) (1 : ℝ)))) (i, j, b) =
        2 * ((g : Matrix (Fin n) (Fin n) ℂ) i i *
          star ((g : Matrix (Fin n) (Fin n) ℂ) j j)).re := by
    intro i j
    rw [Fintype.sum_bool]
    have hmul : ∀ (z : ℂ) (M : Matrix (Fin n) (Fin n) ℂ),
        (∀ a b, M a b = if a = i ∧ b = j then z else 0) →
        (AdM g M) i j = z * ((g : Matrix (Fin n) (Fin n) ℂ) i i *
          star ((g : Matrix (Fin n) (Fin n) ℂ) j j)) := by
      intro z M hM
      simp only [AdM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, star_eq_conjTranspose,
        conjTranspose_apply]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · rw [hM i j, if_pos ⟨rfl, rfl⟩]
          ring
        · intro a _ hai
          rw [hM a j, if_neg (fun h => hai h.1), mul_zero]
        · simp
      · intro b _ hbj
        have hz : ∑ a : Fin n, (g : Matrix (Fin n) (Fin n) ℂ) i a * M a b = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [hM a b, if_neg (fun h => hbj h.2), mul_zero]
        rw [hz, zero_mul]
      · simp
    have hfalse : (AdM g (matEquivReal n (Pi.single (i, j, false) (1 : ℝ)))) i j =
        (g : Matrix (Fin n) (Fin n) ℂ) i i * star ((g : Matrix (Fin n) (Fin n) ℂ) j j) := by
      have h1 := hmul 1 (matEquivReal n (Pi.single (i, j, false) (1 : ℝ))) (by
        intro a b
        apply Complex.ext <;> simp [matEquivReal, Pi.single_apply] <;> split_ifs <;> simp_all)
      simpa using h1
    have htrue : (AdM g (matEquivReal n (Pi.single (i, j, true) (1 : ℝ)))) i j =
        Complex.I * ((g : Matrix (Fin n) (Fin n) ℂ) i i *
          star ((g : Matrix (Fin n) (Fin n) ℂ) j j)) := by
      exact hmul Complex.I (matEquivReal n (Pi.single (i, j, true) (1 : ℝ))) (by
        intro a b
        apply Complex.ext <;> simp [matEquivReal, Pi.single_apply] <;> split_ifs <;> simp_all)
    have hs : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (b : Bool),
        (matEquivReal n).symm M (i, j, b) = if b then (M i j).im else (M i j).re :=
      fun _ _ => rfl
    rw [hs, hs, if_pos rfl, if_neg Bool.false_ne_true, htrue, hfalse]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
    ring
  simp_rw [hterm]
  have hsum : ∑ i : Fin n, ∑ j : Fin n,
      2 * ((g : Matrix (Fin n) (Fin n) ℂ) i i *
        star ((g : Matrix (Fin n) (Fin n) ℂ) j j)).re =
      2 * ((∑ i : Fin n, (g : Matrix (Fin n) (Fin n) ℂ) i i) *
        star (∑ j : Fin n, (g : Matrix (Fin n) (Fin n) ℂ) j j)).re := by
    rw [star_sum, Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  rw [hsum]
  have htr : ∑ i : Fin n, (g : Matrix (Fin n) (Fin n) ℂ) i i =
      (g : Matrix (Fin n) (Fin n) ℂ).trace := rfl
  rw [htr]
  have hnorm : ((g : Matrix (Fin n) (Fin n) ℂ).trace *
      star (g : Matrix (Fin n) (Fin n) ℂ).trace).re =
      ‖(g : Matrix (Fin n) (Fin n) ℂ).trace‖ ^ 2 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hnorm]

private lemma adChar_eq_norm_trace_sq_sub_one {n : ℕ} (hn : 1 ≤ n)
    (g : specialUnitaryGroup (Fin n) ℂ) :
    adChar g = ‖(g : Matrix (Fin n) (Fin n) ℂ).trace‖ ^ 2 - 1 := by
  have h1 : LinearMap.trace ℝ (Matrix (Fin n) (Fin n) ℂ) (AdM g) =
      2 * LinearMap.trace ℝ (skewMat n) (AdU g) := by
    rw [← matEquivSkewProd_conj g, LinearMap.trace_conj', LinearMap.trace_prodMap']
    ring
  have h2 : LinearMap.trace ℝ (skewMat n) (AdU g) = adChar g + 1 := by
    rw [← skewEquivSuProd_conj hn g, LinearMap.trace_conj', LinearMap.trace_prodMap',
      LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
    rfl
  rw [trace_AdM] at h1
  linarith

/-! ### Part 2: Exact maximum `n ^ 2 - 1` and exact minimum `-1` -/

private lemma adChar_le_max {n : ℕ} (hn : 1 ≤ n) (g : specialUnitaryGroup (Fin n) ℂ) :
    adChar g ≤ (n : ℝ) ^ 2 - 1 := by
  rw [adChar_eq_norm_trace_sq_sub_one hn g]
  have hentry : ∀ i : Fin n, ‖(g : Matrix (Fin n) (Fin n) ℂ) i i‖ ≤ 1 := by
    intro i
    have hunit := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i i).re)
      (mem_unitaryGroup_iff.mp g.2.1)
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, one_apply_eq,
      Complex.one_re, Complex.re_sum, RCLike.star_def] at hunit
    have hsq : ‖(g : Matrix (Fin n) (Fin n) ℂ) i i‖ ^ 2 ≤ 1 := by
      have hle : ((g : Matrix (Fin n) (Fin n) ℂ) i i *
          (starRingEnd ℂ) ((g : Matrix (Fin n) (Fin n) ℂ) i i)).re ≤
          ∑ j : Fin n, ((g : Matrix (Fin n) (Fin n) ℂ) i j *
            (starRingEnd ℂ) ((g : Matrix (Fin n) (Fin n) ℂ) i j)).re := by
        refine Finset.single_le_sum (f := fun j =>
          ((g : Matrix (Fin n) (Fin n) ℂ) i j *
            (starRingEnd ℂ) ((g : Matrix (Fin n) (Fin n) ℂ) i j)).re)
          (fun j _ => ?_) (Finset.mem_univ i)
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        exact sq_nonneg _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] at hle
      linarith
    nlinarith [norm_nonneg ((g : Matrix (Fin n) (Fin n) ℂ) i i)]
  have htr : ‖(g : Matrix (Fin n) (Fin n) ℂ).trace‖ ≤ (n : ℝ) := by
    calc ‖(g : Matrix (Fin n) (Fin n) ℂ).trace‖
        = ‖∑ i : Fin n, (g : Matrix (Fin n) (Fin n) ℂ) i i‖ := rfl
      _ ≤ ∑ i : Fin n, ‖(g : Matrix (Fin n) (Fin n) ℂ) i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hentry i
      _ = (n : ℝ) := by simp
  nlinarith [norm_nonneg (g : Matrix (Fin n) (Fin n) ℂ).trace]

private lemma adChar_ge_min {n : ℕ} (hn : 1 ≤ n) (g : specialUnitaryGroup (Fin n) ℂ) :
    (-1 : ℝ) ≤ adChar g := by
  rw [adChar_eq_norm_trace_sq_sub_one hn g]
  linarith [sq_nonneg ‖(g : Matrix (Fin n) (Fin n) ℂ).trace‖]

private lemma diag_exp_mem_SU {n : ℕ} (θ : Fin n → ℝ)
    (hdet : ∏ j : Fin n, Complex.exp ((θ j : ℂ) * Complex.I) = 1) :
    diagonal (fun j => Complex.exp ((θ j : ℂ) * Complex.I)) ∈ specialUnitaryGroup (Fin n) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨?_, by rw [det_diagonal, hdet]⟩
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  funext j
  simp only [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  have h0 : (θ j : ℂ) * Complex.I + (θ j : ℂ) * -Complex.I = 0 := by ring
  rw [h0, Complex.exp_zero]

private lemma adChar_max_attained (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) ^ 2 - 1) ∈ adChar '' maxTorus n := by
  refine ⟨1, ⟨fun _ => 1, by simp⟩, ?_⟩
  rw [adChar_eq_norm_trace_sq_sub_one hn 1]
  have htr : ((1 : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).trace = (n : ℂ) := by
    simp
  rw [htr, Complex.norm_natCast]

private lemma sum_fin_nat (n : ℕ) :
    ∑ j : Fin n, (j : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel]
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel]
      push_cast
      ring

private lemma adChar_min_attained (n : ℕ) (hn : 2 ≤ n) :
    (-1 : ℝ) ∈ adChar '' maxTorus n := by
  let θ : Fin n → ℝ := fun j =>
    Real.pi * ((n - 1 : ℕ) : ℝ) / (n : ℝ) + 2 * Real.pi * (j : ℝ) / (n : ℝ)
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdet : ∏ j : Fin n, Complex.exp ((θ j : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_sum, ← Finset.sum_mul]
    have hsumR : ∑ j : Fin n, θ j = 2 * Real.pi * ((n - 1 : ℕ) : ℝ) := by
      simp only [θ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_div, sum_fin_nat]
      field_simp
      ring
    have hsumC : ∑ j : Fin n, (θ j : ℂ) = (((2 * Real.pi * ((n - 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      rw [← hsumR, Complex.ofReal_sum]
    rw [hsumC]
    have heq : (((2 * Real.pi * ((n - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I =
        ((n - 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [heq, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  let g : specialUnitaryGroup (Fin n) ℂ :=
    ⟨diagonal (fun j => Complex.exp ((θ j : ℂ) * Complex.I)), diag_exp_mem_SU θ hdet⟩
  refine ⟨g, ⟨fun j => Complex.exp ((θ j : ℂ) * Complex.I), rfl⟩, ?_⟩
  rw [adChar_eq_norm_trace_sq_sub_one (by omega) g]
  have htr : (g : Matrix (Fin n) (Fin n) ℂ).trace = 0 := by
    change (diagonal (fun j => Complex.exp ((θ j : ℂ) * Complex.I))).trace = 0
    rw [trace_diagonal]
    let c : ℂ := Complex.exp (((Real.pi * ((n - 1 : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I)
    let ζ : ℂ := Complex.exp (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I)
    have hterm : ∀ j : Fin n, Complex.exp ((θ j : ℂ) * Complex.I) = c * ζ ^ (j : ℕ) := by
      intro j
      simp only [θ, c, ζ, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have him := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero, zero_mul] at him
      have hk1 : (k : ℝ) * (n : ℝ) = 1 := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have : 2 * Real.pi / (n : ℝ) = (k : ℝ) * (2 * Real.pi) := by linarith
        have h2 : 1 / (n : ℝ) = (k : ℝ) := by
          field_simp at this ⊢
          nlinarith
        field_simp at h2
        linarith
      have hkn : k * (n : ℤ) = 1 := by exact_mod_cast hk1
      have hdvd : (n : ℤ) ∣ 1 := ⟨k, by linarith⟩
      have hle : (n : ℤ) ≤ 1 := Int.le_of_dvd one_pos hdvd
      omega
    have hζ_pow : ζ ^ n = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : (n : ℂ) * (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
          2 * Real.pi * Complex.I := by
        push_cast
        field_simp
      rw [heq, Complex.exp_two_pi_mul_I]
    have hgeom : (ζ - 1) * ∑ j ∈ Finset.range n, ζ ^ j = 0 := by
      rw [mul_comm, geom_sum_mul, hζ_pow, sub_self]
    have hsum0 : ∑ j ∈ Finset.range n, ζ ^ j = 0 :=
      (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)
    rw [hsum0, mul_zero]
  rw [htr, norm_zero]
  norm_num

/-! ### Part 3: Regular vanishing `adChar g = 0` for every `n ≥ 2` -/

private noncomputable def expI (x : ℝ) : ℂ :=
  Complex.exp ((x : ℂ) * Complex.I)

private lemma exp_I_injOn {a b : ℝ} (ha1 : -Real.pi < a) (ha2 : a < Real.pi)
    (hb1 : -Real.pi < b) (hb2 : b < Real.pi)
    (h : expI a = expI b) : a = b := by
  unfold expI at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero, zero_mul] at him
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_lt : (k : ℝ) < 1 := by nlinarith
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
  have hk0 : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast hk_lt
    have h2 : -1 < k := by exact_mod_cast hk_gt
    omega
  subst hk0
  simp at him
  exact him

private noncomputable def alpha (r : ℕ) : ℝ :=
  Real.pi / (4 * ((r : ℝ) + 1))

private lemma alpha_pos (r : ℕ) : 0 < alpha r := by
  unfold alpha
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma alpha_le_pi_div_four (r : ℕ) : alpha r ≤ Real.pi / 4 := by
  unfold alpha
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (4 : ℝ) ≤ 4 * ((r : ℝ) + 1) := by
    have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  exact div_le_div_of_nonneg_left (le_of_lt hpi) (by norm_num) h1

private lemma alpha_injective : Function.Injective alpha := by
  intro r s h
  unfold alpha at h
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr : 4 * ((r : ℝ) + 1) ≠ 0 := by positivity
  have hs : 4 * ((s : ℝ) + 1) ≠ 0 := by positivity
  rw [div_eq_div_iff hr hs] at h
  have h1 : (r : ℝ) = (s : ℝ) := by nlinarith
  exact Nat.cast_injective h1

private noncomputable def quadList (r : ℕ) : List ℝ :=
  [alpha r, -alpha r, Real.pi - alpha r, alpha r - Real.pi]

private lemma quadList_sum_exp (r : ℕ) :
    ((quadList r).map expI).sum = 0 := by
  simp only [quadList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h1 : expI (Real.pi - alpha r) = -expI (-alpha r) := by
    unfold expI
    have : (((Real.pi - alpha r : ℝ) : ℂ) * Complex.I) =
        (Real.pi : ℂ) * Complex.I + ((-alpha r : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have h2 : expI (alpha r - Real.pi) = -expI (alpha r) := by
    unfold expI
    have : (((alpha r - Real.pi : ℝ) : ℂ) * Complex.I) =
        ((alpha r : ℝ) : ℂ) * Complex.I + -((Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  rw [h1, h2]
  ring

private lemma quadList_prod_exp (r : ℕ) :
    ((quadList r).map expI).prod = 1 := by
  simp only [quadList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    expI, ← Complex.exp_add]
  have h0' : (alpha r : ℂ) * Complex.I +
      (((-alpha r : ℝ) : ℂ) * Complex.I +
      (((Real.pi - alpha r : ℝ) : ℂ) * Complex.I +
      (((alpha r - Real.pi : ℝ) : ℂ) * Complex.I))) = 0 := by
    push_cast
    ring
  rw [h0', Complex.exp_zero]

private lemma quadList_bounds (r : ℕ) : ∀ x ∈ quadList r, -Real.pi < x ∧ x < Real.pi := by
  intro x hx
  have hpos := alpha_pos r
  have hle := alpha_le_pi_div_four r
  have hpi := Real.pi_pos
  simp only [quadList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> constructor <;> linarith

private lemma quadList_nodup (r : ℕ) : (quadList r).Nodup := by
  have hpos := alpha_pos r
  have hle := alpha_le_pi_div_four r
  have hpi := Real.pi_pos
  simp only [quadList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  refine ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩

private lemma quadList_disjoint {r s : ℕ} (hrs : r ≠ s) :
    List.Disjoint (quadList r) (quadList s) := by
  intro x hxr hxs
  have hne : alpha r ≠ alpha s := fun h => hrs (alpha_injective h)
  have hpr := alpha_pos r
  have hps := alpha_pos s
  have hlr := alpha_le_pi_div_four r
  have hls := alpha_le_pi_div_four s
  have hpi := Real.pi_pos
  simp only [quadList, List.mem_cons, List.not_mem_nil, or_false] at hxr hxs
  rcases hxr with rfl | rfl | rfl | rfl <;> rcases hxs with h | h | h | h <;>
    exact hne (by linarith)

private noncomputable def quadsList : ℕ → List ℝ
  | 0 => []
  | m + 1 => quadList m ++ quadsList m

private lemma quadsList_length (m : ℕ) : (quadsList m).length = 4 * m := by
  induction m with
  | zero => simp [quadsList]
  | succ m ih =>
    simp only [quadsList, List.length_append, quadList, List.length_cons, List.length_nil, ih]
    omega

private lemma quadsList_mem {m : ℕ} {x : ℝ} (hx : x ∈ quadsList m) :
    ∃ r < m, x ∈ quadList r := by
  induction m with
  | zero => simp [quadsList] at hx
  | succ m ih =>
    simp only [quadsList, List.mem_append] at hx
    rcases hx with h | h
    · exact ⟨m, Nat.lt_succ_self m, h⟩
    · obtain ⟨r, hr, hxr⟩ := ih h
      exact ⟨r, Nat.lt_succ_of_lt hr, hxr⟩

private lemma quadsList_nodup (m : ℕ) : (quadsList m).Nodup := by
  induction m with
  | zero => simp [quadsList]
  | succ m ih =>
    rw [quadsList, List.nodup_append]
    refine ⟨quadList_nodup m, ih, fun x hxm y hym hxy => ?_⟩
    subst hxy
    obtain ⟨r, hr, hxr⟩ := quadsList_mem hym
    exact quadList_disjoint (Nat.ne_of_gt hr) hxm hxr

private lemma quadsList_bounds (m : ℕ) : ∀ x ∈ quadsList m, -Real.pi < x ∧ x < Real.pi := by
  intro x hx
  obtain ⟨r, _, hxr⟩ := quadsList_mem hx
  exact quadList_bounds r x hxr

private lemma quadsList_sum_exp (m : ℕ) :
    ((quadsList m).map expI).sum = 0 := by
  induction m with
  | zero => simp [quadsList]
  | succ m ih =>
    simp only [quadsList, List.map_append, List.sum_append, quadList_sum_exp, ih, add_zero]

private lemma quadsList_prod_exp (m : ℕ) :
    ((quadsList m).map expI).prod = 1 := by
  induction m with
  | zero => simp [quadsList]
  | succ m ih =>
    simp only [quadsList, List.map_append, List.prod_append, quadList_prod_exp, ih, mul_one]

private lemma quadList_disjoint_base {r : ℕ} {x : ℝ} (hxr : x ∈ quadList r) :
    x ≠ 0 ∧ x ≠ Real.pi / 3 ∧ x ≠ -(Real.pi / 3) ∧ x ≠ Real.pi / 2 ∧ x ≠ -(Real.pi / 2) := by
  have hpos := alpha_pos r
  have hle := alpha_le_pi_div_four r
  have hpi := Real.pi_pos
  simp only [quadList, List.mem_cons, List.not_mem_nil, or_false] at hxr
  rcases hxr with rfl | rfl | rfl | rfl <;>
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma exp_pi_div_three_add :
    expI (Real.pi / 3) + expI (-(Real.pi / 3)) = 1 := by
  unfold expI
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three]
  push_cast
  ring

private lemma exp_pi_div_two_add :
    expI (Real.pi / 2) + expI (-(Real.pi / 2)) = 0 := by
  unfold expI
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two]
  push_cast
  ring

private lemma exp_neg_pair_mul (a : ℝ) :
    expI a * expI (-a) = 1 := by
  unfold expI
  rw [← Complex.exp_add]
  have h0 : (a : ℂ) * Complex.I + ((-a : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero]

private lemma regular_vanishing_of_list {n : ℕ} (hn : 1 ≤ n) (L : List ℝ) (hlen : L.length = n)
    (hnodup : L.Nodup) (hbnd : ∀ x ∈ L, -Real.pi < x ∧ x < Real.pi)
    (hsum : (L.map expI).sum = 1)
    (hprod : (L.map expI).prod = 1) :
    ∃ g : specialUnitaryGroup (Fin n) ℂ,
      (∃ d : Fin n → ℂ, (g : Matrix (Fin n) (Fin n) ℂ) = diagonal d ∧ Function.Injective d) ∧
      adChar g = 0 := by
  let θ : Fin n → ℝ := fun i => L[i.1]'(hlen ▸ i.2)
  let d : Fin n → ℂ := fun i => expI (θ i)
  have hsum_fin : ∑ i : Fin n, d i = 1 := by
    have heq : ∑ i : Fin n, d i = (L.map expI).sum := by
      subst hlen
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp [d, θ]
    rw [heq, hsum]
  have hprod_fin : ∏ i : Fin n, d i = 1 := by
    have heq : ∏ i : Fin n, d i = (L.map expI).prod := by
      subst hlen
      rw [← List.prod_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp [d, θ]
    rw [heq, hprod]
  let g : specialUnitaryGroup (Fin n) ℂ := ⟨diagonal d, diag_exp_mem_SU θ hprod_fin⟩
  refine ⟨g, ⟨d, rfl, ?_⟩, ?_⟩
  · intro i j hij
    have hi_mem : θ i ∈ L := List.getElem_mem _
    have hj_mem : θ j ∈ L := List.getElem_mem _
    have hθ : θ i = θ j :=
      exp_I_injOn (hbnd _ hi_mem).1 (hbnd _ hi_mem).2 (hbnd _ hj_mem).1 (hbnd _ hj_mem).2 hij
    have hval : i.1 = j.1 := (List.Nodup.getElem_inj_iff hnodup).mp hθ
    exact Fin.ext hval
  · rw [adChar_eq_norm_trace_sq_sub_one hn g]
    have htr : (g : Matrix (Fin n) (Fin n) ℂ).trace = 1 := by
      change (diagonal d).trace = 1
      rw [trace_diagonal, hsum_fin]
    rw [htr, norm_one]
    norm_num

private lemma regular_vanishing_all (n : ℕ) (hn : 2 ≤ n) :
    ∃ g : specialUnitaryGroup (Fin n) ℂ,
      (∃ d : Fin n → ℂ, (g : Matrix (Fin n) (Fin n) ℂ) = diagonal d ∧ Function.Injective d) ∧
      adChar g = 0 := by
  have hpi := Real.pi_pos
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · -- n = 4 + 4 * m
    let m : ℕ := (n - 4) / 4
    let base : List ℝ := [Real.pi / 3, -(Real.pi / 3), Real.pi / 2, -(Real.pi / 2)]
    refine regular_vanishing_of_list (by omega) (base ++ quadsList m) ?_ ?_ ?_ ?_ ?_
    · simp only [List.length_append, base, List.length_cons, List.length_nil, quadsList_length]
      omega
    · rw [List.nodup_append]
      refine ⟨?_, quadsList_nodup m, fun x hxb y hyq hxy => ?_⟩
      · simp only [base, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
      · subst hxy
        obtain ⟨r, _, hxr⟩ := quadsList_mem hyq
        have hdis := quadList_disjoint_base hxr
        simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hxb
        rcases hxb with rfl | rfl | rfl | rfl <;> tauto
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hxb | hxq
      · simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hxb
        rcases hxb with rfl | rfl | rfl | rfl <;> constructor <;> linarith
      · exact quadsList_bounds m x hxq
    · simp only [List.map_append, List.sum_append, quadsList_sum_exp, add_zero, base,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      calc expI (Real.pi / 3) +
            (expI (-(Real.pi / 3)) + (expI (Real.pi / 2) + expI (-(Real.pi / 2))))
          = (expI (Real.pi / 3) + expI (-(Real.pi / 3))) +
            (expI (Real.pi / 2) + expI (-(Real.pi / 2))) := by ring
        _ = 1 + 0 := by rw [exp_pi_div_three_add, exp_pi_div_two_add]
        _ = 1 := add_zero 1
    · simp only [List.map_append, List.prod_append, quadsList_prod_exp, mul_one, base,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      calc expI (Real.pi / 3) *
            (expI (-(Real.pi / 3)) * (expI (Real.pi / 2) * expI (-(Real.pi / 2))))
          = (expI (Real.pi / 3) * expI (-(Real.pi / 3))) *
            (expI (Real.pi / 2) * expI (-(Real.pi / 2))) := by ring
        _ = 1 * 1 := by rw [exp_neg_pair_mul, exp_neg_pair_mul]
        _ = 1 := mul_one 1
  · -- n = 1 + 4 * m (with m ≥ 1 since n ≥ 2)
    let m : ℕ := (n - 1) / 4
    let base : List ℝ := [0]
    refine regular_vanishing_of_list (by omega) (base ++ quadsList m) ?_ ?_ ?_ ?_ ?_
    · simp only [List.length_append, base, List.length_cons, List.length_nil, quadsList_length]
      omega
    · rw [List.nodup_append]
      refine ⟨by simp [base], quadsList_nodup m, fun x hxb y hyq hxy => ?_⟩
      subst hxy
      obtain ⟨r, _, hxr⟩ := quadsList_mem hyq
      have hdis := quadList_disjoint_base hxr
      simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hxb
      subst hxb
      exact hdis.1 rfl
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hxb | hxq
      · simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hxb
        subst hxb
        exact ⟨by linarith, hpi⟩
      · exact quadsList_bounds m x hxq
    · simp [base, quadsList_sum_exp, expI]
    · simp [base, quadsList_prod_exp, expI]
  · -- n = 2 + 4 * m
    let m : ℕ := (n - 2) / 4
    let base : List ℝ := [Real.pi / 3, -(Real.pi / 3)]
    refine regular_vanishing_of_list (by omega) (base ++ quadsList m) ?_ ?_ ?_ ?_ ?_
    · simp only [List.length_append, base, List.length_cons, List.length_nil, quadsList_length]
      omega
    · rw [List.nodup_append]
      refine ⟨?_, quadsList_nodup m, fun x hxb y hyq hxy => ?_⟩
      · simp only [base, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, not_false_eq_true, and_true]
        linarith
      · subst hxy
        obtain ⟨r, _, hxr⟩ := quadsList_mem hyq
        have hdis := quadList_disjoint_base hxr
        simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hxb
        rcases hxb with rfl | rfl <;> tauto
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hxb | hxq
      · simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hxb
        rcases hxb with rfl | rfl <;> constructor <;> linarith
      · exact quadsList_bounds m x hxq
    · simp only [List.map_append, List.sum_append, quadsList_sum_exp, add_zero, base,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, exp_pi_div_three_add]
    · simp only [List.map_append, List.prod_append, quadsList_prod_exp, mul_one, base,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, exp_neg_pair_mul]
  · -- n = 3 + 4 * m
    let m : ℕ := (n - 3) / 4
    let base : List ℝ := [0, Real.pi / 2, -(Real.pi / 2)]
    refine regular_vanishing_of_list (by omega) (base ++ quadsList m) ?_ ?_ ?_ ?_ ?_
    · simp only [List.length_append, base, List.length_cons, List.length_nil, quadsList_length]
      omega
    · rw [List.nodup_append]
      refine ⟨?_, quadsList_nodup m, fun x hxb y hyq hxy => ?_⟩
      · simp only [base, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · subst hxy
        obtain ⟨r, _, hxr⟩ := quadsList_mem hyq
        have hdis := quadList_disjoint_base hxr
        simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hxb
        rcases hxb with rfl | rfl | rfl <;> tauto
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hxb | hxq
      · simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hxb
        rcases hxb with rfl | rfl | rfl <;> constructor <;> linarith
      · exact quadsList_bounds m x hxq
    · simp only [List.map_append, List.sum_append, quadsList_sum_exp, add_zero, base,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, exp_pi_div_two_add]
      simp [expI]
    · simp only [List.map_append, List.prod_append, quadsList_prod_exp, mul_one, base,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, exp_neg_pair_mul]
      simp [expI]

end OMA.S_mo_335458_c2

open OMA.S_mo_335458_c2

theorem OMA.solution : type_of% @OMA.S_mo_335458_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨2, le_rfl, regular_vanishing_all 2 le_rfl⟩
  · intro n hn g
    exact adChar_eq_norm_trace_sq_sub_one hn g
  · intro n hn
    have hn1 : 1 ≤ n := by omega
    have hmaxT := adChar_max_attained n hn1
    have hminT := adChar_min_attained n hn
    refine ⟨⟨hmaxT, ?_⟩, ⟨hminT, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro y ⟨g, _, rfl⟩
      exact adChar_le_max hn1 g
    · rintro y ⟨g, _, rfl⟩
      exact adChar_ge_min hn1 g
    · obtain ⟨g, _, hg⟩ := hmaxT
      exact ⟨g, hg⟩
    · rintro y ⟨g, rfl⟩
      exact adChar_le_max hn1 g
    · obtain ⟨g, _, hg⟩ := hminT
      exact ⟨g, hg⟩
    · rintro y ⟨g, rfl⟩
      exact adChar_ge_min hn1 g
  · intro n hn
    exact regular_vanishing_all n hn
