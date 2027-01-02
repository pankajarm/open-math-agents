import OMAStatements.S_mo_247882_c2
import Mathlib

namespace W28e
open OMA.S_mo_247882_c2 MeasureTheory
open scoped RealInnerProductSpace

lemma vol_toLp {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    volume S = volume ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' S) :=
  ((PiLp.volume_preserving_toLp (Fin n)).measure_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding S).symm

section
variable {n : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1)))
  (Φ : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))

/-- The matrix whose columns are `a` and the images of the basis vectors. -/
noncomputable def M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun j k => Fin.cases (a j) (fun k => Φ (EuclideanSpace.single k 1) j) k

lemma M_orth (ha : ‖a‖ = 1) (hp : ∀ y, ⟪a, Φ y⟫ = 0) : (M a Φ).transpose * M a Φ = 1 := by
  have dot : ∀ x y : EuclideanSpace ℝ (Fin (n + 1)), ∑ j, x j * y j = ⟪x, y⟫ := by
    intro x y
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_comm]
  ext i k
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, M]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k
  · simp only [Fin.cases_zero]
    rw [dot, real_inner_self_eq_norm_sq, ha]; simp
  · simp only [Fin.cases_zero, Fin.cases_succ]
    rw [dot, hp, Matrix.one_apply_ne (Fin.succ_ne_zero k).symm]
  · simp only [Fin.cases_zero, Fin.cases_succ]
    rw [dot, real_inner_comm, hp, Matrix.one_apply_ne (Fin.succ_ne_zero i)]
  · simp only [Fin.cases_succ]
    rw [dot, Φ.inner_map_map]
    by_cases h : i = k
    · subst h; simp
    · rw [Matrix.one_apply_ne (by simpa using h)]
      simp [EuclideanSpace.inner_single_left, h]

/-- The minor obtained by deleting row `i` and the column `a` is `± a i`. -/
lemma minor (ha : ‖a‖ = 1) (hp : ∀ y, ⟪a, Φ y⟫ = 0) (i : Fin (n + 1)) :
    |((M a Φ).submatrix i.succAbove Fin.succ).det| = |a i| := by
  have h1 := M_orth a Φ ha hp
  have hd : (M a Φ).det * (M a Φ).det = 1 := by
    have := congrArg Matrix.det h1
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have hd' : |(M a Φ).det| = 1 := by
    rcases mul_self_eq_one_iff.1 hd with h | h <;> rw [h] <;> simp
  have h2 : (M a Φ).adjugate = (M a Φ).det • (M a Φ).transpose := by
    calc (M a Φ).adjugate = ((M a Φ).transpose * M a Φ) * (M a Φ).adjugate := by rw [h1, one_mul]
      _ = (M a Φ).transpose * (M a Φ * (M a Φ).adjugate) := by rw [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have h3 := congrFun (congrFun h2 0) i
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix] at h3
  have h4 := congrArg abs h3
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h4
  have e : (0 : Fin (n + 1)).succAbove = Fin.succ := by ext; simp
  rw [e] at h4
  rw [h4, Matrix.smul_apply, smul_eq_mul, abs_mul, hd', one_mul]
  rfl

lemma bound (ha : ‖a‖ = 1) (hp : ∀ y, ⟪a, Φ y⟫ = 0) (c : EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) (hi : a i ≠ 0) :
    volume {y | Φ y + c ∈ cube (n + 1)} ≤ ENNReal.ofReal (1 / |a i|) := by
  set N := (M a Φ).submatrix i.succAbove Fin.succ with hN
  have hdet : |LinearMap.det (Matrix.toLin' N)| = |a i| := by
    rw [LinearMap.det_toLin']; exact minor a Φ ha hp i
  have hne : LinearMap.det (Matrix.toLin' N) ≠ 0 := by
    rw [← abs_pos, hdet, abs_pos]; exact hi
  let c' : Fin n → ℝ := fun j => c (i.succAbove j)
  have hsub : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' {y | Φ y + c ∈ cube (n + 1)}
      ⊆ (Matrix.toLin' N) ⁻¹' ((fun z => z + c') ⁻¹' Set.Icc 0 1) := by
    intro y hy
    have hy' : ∀ j, 0 ≤ (Φ (WithLp.toLp 2 y) + c) j ∧ (Φ (WithLp.toLp 2 y) + c) j ≤ 1 := hy
    have key : ∀ j, (Matrix.toLin' N y + c') j = (Φ (WithLp.toLp 2 y) + c) (i.succAbove j) := by
      intro j
      have hexp : (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))
          = ∑ k, y k • EuclideanSpace.single k (1 : ℝ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hexp, map_sum]
      simp only [map_smul]
      simp [Matrix.mulVec, dotProduct, hN, M, c', mul_comm]
    constructor
    · intro j
      change 0 ≤ (Matrix.toLin' N y + c') j
      rw [key]; exact (hy' _).1
    · intro j
      change (Matrix.toLin' N y + c') j ≤ 1
      rw [key]; exact (hy' _).2
  rw [vol_toLp]
  refine (measure_mono hsub).trans ?_
  rw [Measure.addHaar_preimage_linearMap volume hne, measure_preimage_add_right, Real.volume_Icc_pi]
  rw [abs_inv, hdet]
  simp
end

/-- The parametrization of the hyperplane `x 0 + x 1 = 1`, linear part. -/
noncomputable def L (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) where
  toFun y := WithLp.toLp 2 (Fin.cons (y 0 / √2) (Fin.cons (-(y 0 / √2)) (fun i : Fin n => y i.succ)))
  map_add' y z := by
    ext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · simp [add_div]
    · simp [add_div]; ring
    · simp
  map_smul' r y := by
    ext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · simp [mul_div_assoc]
    · simp [mul_div_assoc]
    · simp
  norm_map' y := by
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    change ‖(WithLp.toLp 2 (Fin.cons (y 0 / √2) (Fin.cons (-(y 0 / √2)) (fun i : Fin n => y i.succ))) :
      EuclideanSpace ℝ (Fin (n + 2)))‖ = ‖y‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ (n := n)]
    simp only [Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs, neg_sq, div_pow, h2]
    ring

noncomputable def c0 (n : ℕ) : EuclideanSpace ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 (Fin.cons 0 (Fin.cons 1 (fun _ => 0)))

noncomputable def φ0 (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) where
  toFun y := L n y + c0 n
  linear := (L n).toLinearMap
  map_vadd' p v := by simp [add_assoc]
  norm_map v := (L n).norm_map v

lemma φ_zero (n : ℕ) (y) : φ0 n y 0 = y 0 / √2 := by
  change (L n y + c0 n) 0 = _
  simp [L, c0]
lemma φ_one (n : ℕ) (y) : φ0 n y 1 = 1 - y 0 / √2 := by
  change (L n y + c0 n) (Fin.succ 0) = _
  simp [L, c0]; ring
lemma φ_succ (n : ℕ) (y) (i : Fin n) : φ0 n y i.succ.succ = y i.succ := by
  change (L n y + c0 n) i.succ.succ = _
  simp [L, c0]

lemma s2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)

lemma range_φ (n : ℕ) : Set.range (φ0 n) = {x | x 0 + x 1 = 1} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    simp only [Set.mem_setOf_eq]
    rw [φ_zero, φ_one]; ring
  · intro hx
    have hx' : x 0 + x 1 = 1 := hx
    refine ⟨WithLp.toLp 2 (Fin.cons (√2 * x 0) (fun i : Fin n => x i.succ.succ)), ?_⟩
    have := s2
    ext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · rw [φ_zero]; simp
    · change φ0 n _ 1 = x 1
      rw [φ_one]; simp; linarith
    · rw [φ_succ]; simp

lemma pre_φ (n : ℕ) : φ0 n ⁻¹' cube (n + 2)
    = {y | (0 ≤ y 0 ∧ y 0 ≤ √2) ∧ ∀ i : Fin n, 0 ≤ y i.succ ∧ y i.succ ≤ 1} := by
  have h := s2
  ext y
  simp only [Set.mem_preimage, cube, Set.mem_setOf_eq]
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ]
  have e1 : (Fin.succ 0 : Fin (n + 2)) = 1 := rfl
  rw [e1, φ_zero, φ_one]
  simp only [φ_succ]
  constructor
  · rintro ⟨⟨h1, h2⟩, -, h3⟩
    refine ⟨⟨?_, ?_⟩, h3⟩
    · have := mul_nonneg h1 h.le
      rwa [div_mul_cancel₀ _ h.ne'] at this
    · rwa [div_le_one h] at h2
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 : 0 ≤ y 0 / √2 := by positivity
    have h5 : y 0 / √2 ≤ 1 := (div_le_one h).2 h2
    exact ⟨⟨h4, h5⟩, ⟨by linarith, by linarith⟩, h3⟩

lemma vol_φ (n : ℕ) : volume (φ0 n ⁻¹' cube (n + 2)) = ENNReal.ofReal √2 := by
  rw [pre_φ, vol_toLp]
  have : (WithLp.toLp 2 : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1))) ⁻¹'
      {y | (0 ≤ y 0 ∧ y 0 ≤ √2) ∧ ∀ i : Fin n, 0 ≤ y i.succ ∧ y i.succ ≤ 1}
      = Set.Icc 0 (Fin.cons √2 (fun _ => 1)) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Icc, Pi.le_def, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ, Pi.zero_apply]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, fun i => (h3 i).1⟩, h2, fun i => (h3 i).2⟩
    · rintro ⟨⟨h1, h3⟩, h2, h4⟩
      exact ⟨⟨h1, h2⟩, fun i => ⟨h3 i, h4 i⟩⟩
  rw [this, Real.volume_Icc_pi, Fin.prod_univ_succ]
  simp

end W28e

open W28e in
theorem OMA.solution : type_of% @OMA.S_mo_247882_c2.main := by
  intro n
  refine ⟨?_, φ0 n, range_φ n, pre_φ n, vol_φ n⟩
  intro a r φ ha hr i hi
  have hφ : ∀ y, φ y = φ.linearIsometry y + φ 0 := by
    intro y
    have := φ.map_vadd 0 y
    simpa using this
  have hmem : ∀ y, inner ℝ a (φ y) = r := by
    intro y
    have : φ y ∈ Set.range φ := ⟨y, rfl⟩
    rw [hr] at this
    exact this
  have hp : ∀ y, inner ℝ a (φ.linearIsometry y) = 0 := by
    intro y
    have h1 := hmem y
    rw [hφ, inner_add_right, hmem 0] at h1
    linarith
  have hb := bound a φ.linearIsometry ha hp (φ 0) i hi
  have hset : φ ⁻¹' OMA.S_mo_247882_c2.cube (n + 1)
      = {y | φ.linearIsometry y + φ 0 ∈ OMA.S_mo_247882_c2.cube (n + 1)} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    rw [← hφ]
  rw [hset]
  have hs := s2
  have hai : 0 < |a i| := abs_pos.2 hi
  refine ⟨hb, fun h => hb.trans (ENNReal.ofReal_le_ofReal ?_), fun h => hb.trans_lt ?_⟩
  · rw [div_le_iff₀ hs] at h
    rw [div_le_iff₀ hai]; linarith
  · rw [ENNReal.ofReal_lt_ofReal_iff hs]
    rw [div_lt_iff₀ hs] at h
    rw [div_lt_iff₀ hai]; linarith
