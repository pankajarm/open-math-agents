import OMAStatements.S_mo_422965_c2

/-!
Proof of `OMA.S_mo_422965_c2.main`.
Credit: @pankajarm; parent statement statements/mo-422965.lean by @faddat (pull request 92838);
parent proof proofs/mo-422965.lean originally by @zarnab222-dev (pull request 94068) and shortened
by @jacksundaynature (pull request 188945) and @hamehrabi (pull request 230878).
-/

namespace OMA.S_mo_422965_c2

open Matrix Polynomial

/-! ### Part 1: Bullet 1 (energy-norm equivalence, parent conjunct) -/

private lemma bullet1 :
    ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosDef) (i_min i_max : Fin n),
      (∀ j, hB.isHermitian.eigenvalues i_min ≤ hB.isHermitian.eigenvalues j) →
      (∀ j, hB.isHermitian.eigenvalues j ≤ hB.isHermitian.eigenvalues i_max) →
      ∀ z : Fin n → ℝ,
        Real.sqrt (hB.isHermitian.eigenvalues i_min) * Real.sqrt (z ⬝ᵥ z)
            ≤ Real.sqrt (z ⬝ᵥ B.mulVec z) ∧
          Real.sqrt (z ⬝ᵥ B.mulVec z)
            ≤ Real.sqrt (hB.isHermitian.eigenvalues i_max) * Real.sqrt (z ⬝ᵥ z) := by
  intro n B hB i_min i_max hmin hmax z
  have h1 := Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
  have hs := hB.isHermitian.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at hs h1
  set U := (hB.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set μ := hB.isHermitian.eigenvalues
  have hzz : (Uᵀ *ᵥ z) ⬝ᵥ (Uᵀ *ᵥ z) = z ⬝ᵥ z := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, h1, one_mulVec]
  have hzB : z ⬝ᵥ B *ᵥ z = ∑ i, μ i * ((Uᵀ *ᵥ z) i * (Uᵀ *ᵥ z) i) := by
    rw [hs, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp [dotProduct, mulVec_diagonal, mul_left_comm]
  rw [← Real.sqrt_mul (hB.posSemidef.eigenvalues_nonneg _),
    ← Real.sqrt_mul (hB.posSemidef.eigenvalues_nonneg _), ← hzz, hzB, dotProduct,
    Finset.mul_sum, Finset.mul_sum]
  exact ⟨Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hmin i) (mul_self_nonneg _)),
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hmax i) (mul_self_nonneg _))⟩

/-! ### Part 2: Bullet 2 (Euclidean transfer) and sharpness on extreme eigenvectors -/

private lemma euclid_transfer {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {i_min i_max : Fin n}
    (hmin : ∀ j, hB.isHermitian.eigenvalues i_min ≤ hB.isHermitian.eigenvalues j)
    (hmax : ∀ j, hB.isHermitian.eigenvalues j ≤ hB.isHermitian.eigenvalues i_max)
    {C : ℝ} (hC : 0 ≤ C) {x x0 xk : Fin n → ℝ}
    (hbound : energyNorm B (x - xk) ≤ C * energyNorm B (x - x0)) :
    euclidNorm (x - xk) ≤
      Real.sqrt (hB.isHermitian.eigenvalues i_max / hB.isHermitian.eigenvalues i_min) *
        C * euclidNorm (x - x0) := by
  have hmin_pos : 0 < hB.isHermitian.eigenvalues i_min := hB.eigenvalues_pos i_min
  have hmax_pos : 0 < hB.isHermitian.eigenvalues i_max := hB.eigenvalues_pos i_max
  have hsmin_pos : 0 < Real.sqrt (hB.isHermitian.eigenvalues i_min) := Real.sqrt_pos.mpr hmin_pos
  have hk_lo := (bullet1 n B hB i_min i_max hmin hmax (x - xk)).1
  have h0_hi := (bullet1 n B hB i_min i_max hmin hmax (x - x0)).2
  have hchain : Real.sqrt (hB.isHermitian.eigenvalues i_min) * euclidNorm (x - xk) ≤
      Real.sqrt (hB.isHermitian.eigenvalues i_max) * C * euclidNorm (x - x0) := by
    calc Real.sqrt (hB.isHermitian.eigenvalues i_min) * euclidNorm (x - xk)
        ≤ energyNorm B (x - xk) := hk_lo
      _ ≤ C * energyNorm B (x - x0) := hbound
      _ ≤ C * (Real.sqrt (hB.isHermitian.eigenvalues i_max) * euclidNorm (x - x0)) :=
            mul_le_mul_of_nonneg_left h0_hi hC
      _ = Real.sqrt (hB.isHermitian.eigenvalues i_max) * C * euclidNorm (x - x0) := by ring
  rw [Real.sqrt_div (le_of_lt hmax_pos)]
  have hdiv : euclidNorm (x - xk) ≤
      (Real.sqrt (hB.isHermitian.eigenvalues i_max) * C * euclidNorm (x - x0)) /
        Real.sqrt (hB.isHermitian.eigenvalues i_min) :=
    (le_div_iff₀ hsmin_pos).mpr (by linarith)
  linarith [show (Real.sqrt (hB.isHermitian.eigenvalues i_max) * C * euclidNorm (x - x0)) /
      Real.sqrt (hB.isHermitian.eigenvalues i_min) =
      Real.sqrt (hB.isHermitian.eigenvalues i_max) /
        Real.sqrt (hB.isHermitian.eigenvalues i_min) * C * euclidNorm (x - x0) by ring]

private lemma bullet2_and_sharpness :
    ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosDef) (i_min i_max : Fin n),
      (∀ j, hB.isHermitian.eigenvalues i_min ≤ hB.isHermitian.eigenvalues j) →
      (∀ j, hB.isHermitian.eigenvalues j ≤ hB.isHermitian.eigenvalues i_max) →
      let μ_min := hB.isHermitian.eigenvalues i_min
      let μ_max := hB.isHermitian.eigenvalues i_max
      let κ := μ_max / μ_min
      (∀ (C : ℝ), 0 ≤ C → ∀ (x x0 xk : Fin n → ℝ),
        energyNorm B (x - xk) ≤ C * energyNorm B (x - x0) →
        euclidNorm (x - xk) ≤ Real.sqrt κ * C * euclidNorm (x - x0)) ∧
      (∀ (k : ℕ) (x x0 xk : Fin n → ℝ),
        energyNorm B (x - xk) ≤
          ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * energyNorm B (x - x0) →
        euclidNorm (x - xk) ≤
          Real.sqrt κ * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * euclidNorm (x - x0)) ∧
      (∃ z_min z_max : Fin n → ℝ, z_min ≠ 0 ∧ z_max ≠ 0 ∧
        energyNorm B z_min = Real.sqrt μ_min * euclidNorm z_min ∧
        energyNorm B z_max = Real.sqrt μ_max * euclidNorm z_max ∧
        euclidNorm z_min * energyNorm B z_max =
          Real.sqrt κ * energyNorm B z_min * euclidNorm z_max) := by
  intro n B hB i_min i_max hmin hmax μ_min μ_max κ
  have hmin_pos : 0 < μ_min := hB.eigenvalues_pos i_min
  have hmax_pos : 0 < μ_max := hB.eigenvalues_pos i_max
  have hmin_le_max : μ_min ≤ μ_max := hmin i_max
  have hκ_ge1 : 1 ≤ κ := (one_le_div hmin_pos).mpr hmin_le_max
  have hsκ_ge1 : 1 ≤ Real.sqrt κ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hκ_ge1
  refine ⟨fun C hC x x0 xk hb => euclid_transfer hB hmin hmax hC hb, ?_, ?_⟩
  · intro k x x0 xk hb
    have hq_nonneg : 0 ≤ (Real.sqrt κ - 1) / (Real.sqrt κ + 1) :=
      div_nonneg (by linarith) (by linarith)
    exact euclid_transfer hB hmin hmax (pow_nonneg hq_nonneg k) hb
  · have h1 := Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
    have h2 := Unitary.coe_star_mul_self hB.isHermitian.eigenvectorUnitary
    have hs := hB.isHermitian.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at hs h1 h2
    set U := (hB.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    set μ := hB.isHermitian.eigenvalues
    let z_min : Fin n → ℝ := U *ᵥ Pi.single i_min 1
    let z_max : Fin n → ℝ := U *ᵥ Pi.single i_max 1
    have hnorm_unit : ∀ i : Fin n, euclidNorm (U *ᵥ Pi.single i 1) = 1 := by
      intro i
      unfold euclidNorm
      have hdot : (U *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (U *ᵥ Pi.single i 1) = 1 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h2, one_mulVec, dotProduct]
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi
          simp [Pi.single_eq_of_ne hxi]
        · simp
      rw [hdot, Real.sqrt_one]
    have henergy_eig : ∀ i : Fin n, energyNorm B (U *ᵥ Pi.single i 1) = Real.sqrt (μ i) := by
      intro i
      unfold energyNorm
      have hUte : Uᵀ *ᵥ (U *ᵥ Pi.single i (1 : ℝ)) = Pi.single i 1 := by
        rw [mulVec_mulVec, h2, one_mulVec]
      have hdot : (U *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ B *ᵥ (U *ᵥ Pi.single i 1) = μ i := by
        rw [hs, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hUte]
        simp only [dotProduct, mulVec_diagonal, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi
          simp [Pi.single_eq_of_ne hxi]
        · simp
      rw [hdot]
    have hne : ∀ i : Fin n, U *ᵥ Pi.single i (1 : ℝ) ≠ 0 := by
      intro i h0
      have := hnorm_unit i
      rw [h0] at this
      simp [euclidNorm] at this
    refine ⟨z_min, z_max, hne i_min, hne i_max, ?_, ?_, ?_⟩
    · rw [henergy_eig i_min, hnorm_unit i_min, mul_one]
    · rw [henergy_eig i_max, hnorm_unit i_max, mul_one]
    · rw [hnorm_unit i_min, hnorm_unit i_max, henergy_eig i_min, henergy_eig i_max,
        one_mul, mul_one]
      have hsmin_ne : Real.sqrt μ_min ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hmin_pos)
      change Real.sqrt μ_max = Real.sqrt (μ_max / μ_min) * Real.sqrt μ_min
      rw [Real.sqrt_div (le_of_lt hmax_pos), div_mul_cancel₀ _ hsmin_ne]

/-! ### Part 3: Chebyshev polynomials and unconditional CG error estimates -/

private noncomputable def chebT : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X
  | k + 2 => C 2 * X * chebT (k + 1) - chebT k

private lemma chebT_natDegree_le : ∀ k : ℕ, (chebT k).natDegree ≤ k
  | 0 => by simp [chebT]
  | 1 => by simp [chebT]
  | k + 2 => by
      simp only [chebT]
      have h1 := chebT_natDegree_le (k + 1)
      have h0 := chebT_natDegree_le k
      have hmul : (C (2 : ℝ) * X * chebT (k + 1)).natDegree ≤ k + 2 := by
        calc (C (2 : ℝ) * X * chebT (k + 1)).natDegree
            ≤ (C (2 : ℝ) * X).natDegree + (chebT (k + 1)).natDegree := natDegree_mul_le
          _ ≤ (C (2 : ℝ)).natDegree + X.natDegree + (chebT (k + 1)).natDegree := by
                gcongr
                exact natDegree_mul_le
          _ ≤ 0 + 1 + (k + 1) := by simp [h1]
          _ = k + 2 := by omega
      exact le_trans (natDegree_sub_le _ _) (max_le hmul (by omega))

private lemma chebT_eval_cos : ∀ (k : ℕ) (θ : ℝ), (chebT k).eval (Real.cos θ) = Real.cos (k * θ)
  | 0, θ => by simp [chebT]
  | 1, θ => by simp [chebT]
  | k + 2, θ => by
      simp only [chebT, eval_sub, eval_mul, eval_C, eval_X,
        chebT_eval_cos (k + 1) θ, chebT_eval_cos k θ]
      have hadd := Real.cos_add ((k + 1 : ℕ) * θ) θ
      have hsub := Real.cos_sub ((k + 1 : ℕ) * θ) θ
      have h1 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have h2 : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [h1, h2, hadd, hsub]
      ring

private lemma chebT_abs_le_one (k : ℕ) {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    |(chebT k).eval t| ≤ 1 := by
  have hcos : Real.cos (Real.arccos t) = t := Real.cos_arccos ht1 ht2
  rw [← hcos, chebT_eval_cos]
  exact Real.abs_cos_le_one _

private lemma chebT_eval_half_add_inv :
    ∀ (k : ℕ) {u : ℝ}, u ≠ 0 → (chebT k).eval ((u + u⁻¹) / 2) = (u ^ k + (u⁻¹) ^ k) / 2
  | 0, u, _ => by simp [chebT]
  | 1, u, _ => by simp [chebT]
  | k + 2, u, hu => by
      simp only [chebT, eval_sub, eval_mul, eval_C, eval_X,
        chebT_eval_half_add_inv (k + 1) hu, chebT_eval_half_add_inv k hu, inv_pow]
      field_simp [hu]
      ring

private lemma aeval_eq_spectral {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian)
    (p : Polynomial ℝ) :
    Polynomial.aeval B p =
      (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        diagonal (fun i => p.eval (hB.eigenvalues i)) *
        (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  have h1 := Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have h2 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hs := hB.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at hs h1 h2
  set U := (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set μ := hB.eigenvalues
  have hpow : ∀ m : ℕ, B ^ m = U * diagonal (fun i => (μ i) ^ m) * Uᵀ := by
    intro m
    induction m with
    | zero =>
        simp only [pow_zero, diagonal_one, Matrix.mul_one, h1]
    | succ m ih =>
        rw [pow_succ, ih]
        conv_lhs => rw [hs]
        calc U * diagonal (fun i => μ i ^ m) * Uᵀ * (U * diagonal (RCLike.ofReal ∘ μ) * Uᵀ)
            = U * (diagonal (fun i => μ i ^ m) * diagonal μ) * Uᵀ := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc Uᵀ, h2, Matrix.one_mul]
                rfl
          _ = U * diagonal (fun i => μ i ^ (m + 1)) * Uᵀ := by
                rw [diagonal_mul_diagonal]
                have hd : (fun i => μ i ^ m * μ i) = fun i => μ i ^ (m + 1) := by
                  ext i
                  rw [pow_succ]
                rw [hd]
  refine Polynomial.induction_on' p (fun p q hp hq => ?_) (fun m a => ?_)
  · rw [map_add, hp, hq]
    simp only [eval_add]
    have hdiag : diagonal (fun i => p.eval (μ i) + q.eval (μ i)) =
        diagonal (fun i => p.eval (μ i)) + diagonal (fun i => q.eval (μ i)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul]
  · rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, hpow m]
    have hdiag : diagonal (fun i => (monomial m a).eval (μ i)) =
        a • diagonal (fun i => μ i ^ m) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [eval_monomial]
      · simp [hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]

private lemma energyNorm_aeval_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {M : ℝ} (hM : 0 ≤ M) (p : Polynomial ℝ)
    (hp : ∀ i, |p.eval (hB.isHermitian.eigenvalues i)| ≤ M) (v : Fin n → ℝ) :
    energyNorm B (Polynomial.aeval B p *ᵥ v) ≤ M * energyNorm B v := by
  have h1 := Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
  have h2 := Unitary.coe_star_mul_self hB.isHermitian.eigenvectorUnitary
  have hs := hB.isHermitian.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at hs h1 h2
  set U := (hB.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set μ := hB.isHermitian.eigenvalues
  have hquad : ∀ z : Fin n → ℝ, z ⬝ᵥ B *ᵥ z = ∑ i, μ i * ((Uᵀ *ᵥ z) i) ^ 2 := by
    intro z
    rw [hs, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, mulVec_diagonal, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hUtp : Uᵀ *ᵥ (Polynomial.aeval B p *ᵥ v) = fun i => p.eval (μ i) * (Uᵀ *ᵥ v) i := by
    rw [aeval_eq_spectral hB.isHermitian p, mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h2, Matrix.one_mul, ← mulVec_mulVec]
    ext i
    exact mulVec_diagonal _ _ i
  unfold energyNorm
  have hle_sq : (Polynomial.aeval B p *ᵥ v) ⬝ᵥ B *ᵥ (Polynomial.aeval B p *ᵥ v) ≤
      M ^ 2 * (v ⬝ᵥ B *ᵥ v) := by
    rw [hquad, hquad, hUtp, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hμ : 0 ≤ μ i := hB.posSemidef.eigenvalues_nonneg i
    have hp_sq : p.eval (μ i) ^ 2 ≤ M ^ 2 := by
      have h := hp i
      have h1' : |p.eval (μ i)| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg (p.eval (μ i))]
      rwa [sq_abs] at h1'
    have hnonneg : 0 ≤ μ i * (Uᵀ *ᵥ v) i ^ 2 := mul_nonneg hμ (sq_nonneg _)
    calc μ i * (p.eval (μ i) * (Uᵀ *ᵥ v) i) ^ 2
        = p.eval (μ i) ^ 2 * (μ i * (Uᵀ *ᵥ v) i ^ 2) := by ring
      _ ≤ M ^ 2 * (μ i * (Uᵀ *ᵥ v) i ^ 2) := mul_le_mul_of_nonneg_right hp_sq hnonneg
  calc Real.sqrt ((Polynomial.aeval B p *ᵥ v) ⬝ᵥ B *ᵥ (Polynomial.aeval B p *ᵥ v))
      ≤ Real.sqrt (M ^ 2 * (v ⬝ᵥ B *ᵥ v)) := Real.sqrt_le_sqrt hle_sq
    _ = Real.sqrt (M ^ 2) * Real.sqrt (v ⬝ᵥ B *ᵥ v) := Real.sqrt_mul (sq_nonneg M) _
    _ = M * Real.sqrt (v ⬝ᵥ B *ᵥ v) := by rw [Real.sqrt_sq hM]

private lemma cg_chebyshev_bounds :
    ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosDef) (i_min i_max : Fin n),
      (∀ j, hB.isHermitian.eigenvalues i_min ≤ hB.isHermitian.eigenvalues j) →
      (∀ j, hB.isHermitian.eigenvalues j ≤ hB.isHermitian.eigenvalues i_max) →
      let κ := hB.isHermitian.eigenvalues i_max / hB.isHermitian.eigenvalues i_min
      ∀ (k : ℕ) (x x0 xk : Fin n → ℝ), IsCGIterate B x x0 k xk →
        energyNorm B (x - xk) ≤
          2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * energyNorm B (x - x0) ∧
        euclidNorm (x - xk) ≤
          2 * Real.sqrt κ * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * euclidNorm (x - x0) := by
  intro n B hB i_min i_max hmin hmax κ k x x0 xk hcg
  set μ_min := hB.isHermitian.eigenvalues i_min
  set μ_max := hB.isHermitian.eigenvalues i_max
  have hκ_def : κ = μ_max / μ_min := rfl
  have hmin_pos : 0 < μ_min := hB.eigenvalues_pos i_min
  have hmax_pos : 0 < μ_max := hB.eigenvalues_pos i_max
  have hmin_le_max : μ_min ≤ μ_max := hmin i_max
  have hκ_ge1 : 1 ≤ κ := (one_le_div hmin_pos).mpr hmin_le_max
  have hsκ_ge1 : 1 ≤ Real.sqrt κ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hκ_ge1
  have hq_nonneg : 0 ≤ (Real.sqrt κ - 1) / (Real.sqrt κ + 1) :=
    div_nonneg (by linarith) (by linarith)
  have hB_bound : energyNorm B (x - xk) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * energyNorm B (x - x0) := by
    rcases eq_or_lt_of_le hmin_le_max with heq | hlt
    · -- All eigenvalues equal μ_min, so κ = 1
      have hκ1 : κ = 1 := by
        rw [hκ_def, ← heq, div_self (ne_of_gt hmin_pos)]
      rw [hκ1, Real.sqrt_one]
      cases k with
      | zero =>
          have h1 := hcg 1 (by simp) (by simp)
          simp only [map_one, one_mulVec] at h1
          have hnn : 0 ≤ energyNorm B (x - x0) := Real.sqrt_nonneg _
          norm_num
          linarith
      | succ k =>
          let p : Polynomial ℝ := 1 - C (μ_min⁻¹) * X
          have hp_deg : p.natDegree ≤ k + 1 := by
            have h1 : (C (μ_min⁻¹) * X).natDegree ≤ 1 := by
              calc (C (μ_min⁻¹) * X).natDegree
                  ≤ (C (μ_min⁻¹)).natDegree + X.natDegree := natDegree_mul_le
                _ = 1 := by simp
            exact le_trans (natDegree_sub_le _ _) (max_le (by simp) (by omega))
          have hp0 : p.eval 0 = 1 := by simp [p]
          have hpe : ∀ j, |p.eval (hB.isHermitian.eigenvalues j)| ≤ 0 := by
            intro j
            have hμj : hB.isHermitian.eigenvalues j = μ_min :=
              le_antisymm (heq ▸ hmax j) (hmin j)
            simp [p, hμj, inv_mul_cancel₀ (ne_of_gt hmin_pos)]
          have hle := le_trans (hcg p hp_deg hp0) (energyNorm_aeval_le hB le_rfl p hpe (x - x0))
          simpa using hle
    · -- Strictly distinct extreme eigenvalues, μ_min < μ_max so κ > 1
      have hdiff_pos : 0 < μ_max - μ_min := by linarith
      have hκ_gt1 : 1 < κ := (one_lt_div hmin_pos).mpr hlt
      have hsκ_gt1 : 1 < Real.sqrt κ := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) hκ_gt1
      have hsκ_sq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (by linarith)
      let u : ℝ := (Real.sqrt κ + 1) / (Real.sqrt κ - 1)
      have hu_pos : 0 < u := div_pos (by linarith) (by linarith)
      have hu_ne : u ≠ 0 := ne_of_gt hu_pos
      have hu_inv : u⁻¹ = (Real.sqrt κ - 1) / (Real.sqrt κ + 1) := by
        dsimp only [u]
        rw [inv_div]
      have ht0_eq : (u + u⁻¹) / 2 = (μ_max + μ_min) / (μ_max - μ_min) := by
        have hs1 : Real.sqrt κ - 1 ≠ 0 := by linarith
        have hs2 : Real.sqrt κ + 1 ≠ 0 := by linarith
        have hstep1 : (u + u⁻¹) / 2 = (κ + 1) / (κ - 1) := by
          rw [hu_inv]
          dsimp only [u]
          field_simp [hs1, hs2, show κ - 1 ≠ 0 by linarith]
          nlinarith [hsκ_sq]
        rw [hstep1, hκ_def]
        field_simp [ne_of_gt hmin_pos, ne_of_gt hdiff_pos]
      let L : Polynomial ℝ := C ((μ_max + μ_min) / (μ_max - μ_min)) - C (2 / (μ_max - μ_min)) * X
      have hL_deg : L.natDegree ≤ 1 := by
        have h1 : (C (2 / (μ_max - μ_min)) * X).natDegree ≤ 1 := by
          calc (C (2 / (μ_max - μ_min)) * X).natDegree
              ≤ (C (2 / (μ_max - μ_min))).natDegree + X.natDegree := natDegree_mul_le
            _ = 1 := by simp
        exact le_trans (natDegree_sub_le _ _) (max_le (by simp) h1)
      have hL0 : L.eval 0 = (u + u⁻¹) / 2 := by
        simp [L, ht0_eq]
      let T0 : ℝ := (chebT k).eval ((u + u⁻¹) / 2)
      have hT0_eq : T0 = (u ^ k + (u⁻¹) ^ k) / 2 := chebT_eval_half_add_inv k hu_ne
      have hT0_pos : 0 < T0 := by
        rw [hT0_eq]
        have h1 : 0 < u ^ k := pow_pos hu_pos k
        have h2 : 0 < (u⁻¹) ^ k := pow_pos (inv_pos.mpr hu_pos) k
        linarith
      let p : Polynomial ℝ := C (T0⁻¹) * (chebT k).comp L
      have hp_deg : p.natDegree ≤ k := by
        calc p.natDegree
            ≤ (C (T0⁻¹)).natDegree + ((chebT k).comp L).natDegree := natDegree_mul_le
          _ ≤ 0 + (chebT k).natDegree * L.natDegree := by
                simp only [natDegree_C, zero_add]
                exact natDegree_comp_le
          _ ≤ k * 1 := by
                simp only [zero_add]
                exact Nat.mul_le_mul (chebT_natDegree_le k) hL_deg
          _ = k := mul_one k
      have hp0 : p.eval 0 = 1 := by
        simp only [p, eval_mul, eval_C, eval_comp, hL0]
        exact inv_mul_cancel₀ (ne_of_gt hT0_pos)
      have hbound_val : T0⁻¹ ≤ 2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k := by
        rw [← hu_inv, hT0_eq]
        have h1 : 0 < u ^ k := pow_pos hu_pos k
        have h2 : 0 < (u⁻¹) ^ k := pow_pos (inv_pos.mpr hu_pos) k
        rw [inv_div, div_le_iff₀ (by linarith)]
        have hprod : (u⁻¹) ^ k * u ^ k = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hu_ne, one_pow]
        nlinarith [mul_nonneg (le_of_lt h2) (le_of_lt h2)]
      have hpe : ∀ j, |p.eval (hB.isHermitian.eigenvalues j)| ≤
          2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k := by
        intro j
        set lam := hB.isHermitian.eigenvalues j
        have hlam_lo : μ_min ≤ lam := hmin j
        have hlam_hi : lam ≤ μ_max := hmax j
        have hL_eval : L.eval lam = (μ_max + μ_min - 2 * lam) / (μ_max - μ_min) := by
          simp only [L, eval_sub, eval_mul, eval_C, eval_X]
          field_simp [ne_of_gt hdiff_pos]
        have hL_ge : -1 ≤ L.eval lam := by
          rw [hL_eval, le_div_iff₀ hdiff_pos]
          linarith
        have hL_le : L.eval lam ≤ 1 := by
          rw [hL_eval, div_le_iff₀ hdiff_pos]
          linarith
        simp only [p, eval_mul, eval_C, eval_comp, abs_mul,
          abs_of_pos (inv_pos.mpr hT0_pos)]
        calc T0⁻¹ * |(chebT k).eval (L.eval lam)|
            ≤ T0⁻¹ * 1 := mul_le_mul_of_nonneg_left (chebT_abs_le_one k hL_ge hL_le)
                (le_of_lt (inv_pos.mpr hT0_pos))
          _ = T0⁻¹ := mul_one _
          _ ≤ 2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k := hbound_val
      have hM_nonneg : 0 ≤ 2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k :=
        mul_nonneg (by norm_num) (pow_nonneg hq_nonneg k)
      exact le_trans (hcg p hp_deg hp0) (energyNorm_aeval_le hB hM_nonneg p hpe (x - x0))
  refine ⟨hB_bound, ?_⟩
  have hC_nonneg : 0 ≤ 2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k :=
    mul_nonneg (by norm_num) (pow_nonneg hq_nonneg k)
  have htr := euclid_transfer hB hmin hmax hC_nonneg hB_bound
  linarith [show Real.sqrt κ * (2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k) * euclidNorm (x - x0) =
      2 * Real.sqrt κ * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * euclidNorm (x - x0) by ring]

/-! ### Part 4: Necessity of the factor 2 in the k = 1 CG B-norm bound -/

private lemma factor_two_necessary :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.PosDef) (i_min i_max : Fin 2),
      (∀ j, hB.isHermitian.eigenvalues i_min ≤ hB.isHermitian.eigenvalues j) ∧
      (∀ j, hB.isHermitian.eigenvalues j ≤ hB.isHermitian.eigenvalues i_max) ∧
      let κ := hB.isHermitian.eigenvalues i_max / hB.isHermitian.eigenvalues i_min
      ∃ (x x0 x1 : Fin 2 → ℝ) (α : ℝ),
        x1 = x0 + α • (B *ᵥ (x - x0)) ∧
        IsCGIterate B x x0 1 x1 ∧
        ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ 1 * energyNorm B (x - x0) <
          energyNorm B (x - x1) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
  have hB : B.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  set μ := hB.isHermitian.eigenvalues
  have htr : μ 0 + μ 1 = 5 := by
    have h := hB.isHermitian.trace_eq_sum_eigenvalues
    simp only [B, trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.ofReal_real_eq_id, id_eq] at h
    linarith
  have hdet : μ 0 * μ 1 = 4 := by
    have h := hB.isHermitian.det_eq_prod_eigenvalues
    simp only [B, det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.ofReal_real_eq_id, id_eq] at h
    linarith
  have hquad : (μ 0 - 1) * (μ 0 - 4) = 0 := by linear_combination μ 0 * htr - hdet
  have hcases : (μ 0 = 1 ∧ μ 1 = 4) ∨ (μ 0 = 4 ∧ μ 1 = 1) := by
    rcases mul_eq_zero.mp hquad with h1 | h4
    · left
      exact ⟨by linarith, by linarith⟩
    · right
      exact ⟨by linarith, by linarith⟩
  have hex_minmax : ∃ i_min i_max : Fin 2,
      (∀ j, μ i_min ≤ μ j) ∧ (∀ j, μ j ≤ μ i_max) ∧ μ i_min = 1 ∧ μ i_max = 4 := by
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨0, 1, Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩,
        Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩, h0, h1⟩
    · refine ⟨1, 0, Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩,
        Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩, h1, h0⟩
  obtain ⟨i_min, i_max, hmin, hmax, hμ_min, hμ_max⟩ := hex_minmax
  let x : Fin 2 → ℝ := ![2, 1]
  let x0 : Fin 2 → ℝ := 0
  let α : ℝ := 5 / 17
  let x1 : Fin 2 → ℝ := x0 + α • (B *ᵥ (x - x0))
  refine ⟨B, hB, i_min, i_max, hmin, hmax, x, x0, x1, α, rfl, ?_, ?_⟩
  · -- Prove IsCGIterate B x x0 1 x1
    intro p hp_deg hp0
    have hp_eq : p = C 1 + C (p.coeff 1) * X := by
      ext k
      match k with
      | 0 =>
          have : p.coeff 0 = 1 := by rw [Polynomial.coeff_zero_eq_eval_zero, hp0]
          simp [this]
      | 1 => simp [Polynomial.coeff_one]
      | k + 2 =>
          have hgt : p.natDegree < k + 2 := by omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_one]
    set c : ℝ := p.coeff 1
    have hpa : Polynomial.aeval B p = (1 : Matrix (Fin 2) (Fin 2) ℝ) + c • B := by
      rw [hp_eq, map_add, map_mul, aeval_C, aeval_C, aeval_X, map_one,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    have hquad_p : (Polynomial.aeval B p *ᵥ (x - x0)) ⬝ᵥ B *ᵥ (Polynomial.aeval B p *ᵥ (x - x0)) =
        36 / 17 + 68 * (c + 5 / 17) ^ 2 := by
      rw [hpa]
      simp only [x, x0, B, sub_zero, add_mulVec, one_mulVec, smul_mulVec, mulVec_diagonal,
        dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hquad_x1 : (x - x1) ⬝ᵥ B *ᵥ (x - x1) = 36 / 17 := by
      simp only [x, x0, x1, α, B, sub_zero, zero_add, mulVec_diagonal,
        dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    unfold energyNorm
    rw [hquad_p, hquad_x1]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (c + 5 / 17)])
  · -- Prove ((√4 - 1)/(√4 + 1))^1 * ‖x - x0‖_B < ‖x - x1‖_B
    have hκ : hB.isHermitian.eigenvalues i_max / hB.isHermitian.eigenvalues i_min = 4 := by
      show μ i_max / μ i_min = 4
      rw [hμ_max, hμ_min]
      norm_num
    have hsκ : Real.sqrt (hB.isHermitian.eigenvalues i_max / hB.isHermitian.eigenvalues i_min) = 2 := by
      rw [hκ]
      norm_num
    have hquad_x0 : (x - x0) ⬝ᵥ B *ᵥ (x - x0) = 8 := by
      simp only [x, x0, B, sub_zero, mulVec_diagonal, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hquad_x1 : (x - x1) ⬝ᵥ B *ᵥ (x - x1) = 36 / 17 := by
      simp only [x, x0, x1, α, B, sub_zero, zero_add, mulVec_diagonal,
        dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    unfold energyNorm
    rw [hsκ, hquad_x0, hquad_x1]
    have h1 : ((2 - 1 : ℝ) / (2 + 1)) ^ 1 * Real.sqrt 8 = Real.sqrt (8 / 9) := by
      have h3 : ((2 - 1 : ℝ) / (2 + 1)) ^ 1 = Real.sqrt (1 / 9) := by
        rw [pow_one]
        have : (1 / 9 : ℝ) = (1 / 3) ^ 2 := by norm_num
        rw [this, Real.sqrt_sq (by norm_num)]
        norm_num
      rw [h3, ← Real.sqrt_mul (by norm_num)]
      norm_num
    rw [h1]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end OMA.S_mo_422965_c2

open OMA.S_mo_422965_c2

theorem OMA.solution : type_of% @OMA.S_mo_422965_c2.main :=
  ⟨bullet1, bullet2_and_sharpness, cg_chebyshev_bounds, factor_two_necessary⟩
